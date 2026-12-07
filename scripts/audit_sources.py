"""Refresh source fingerprints, numbered statements, and the forward-citation lookup."""
import hashlib
import json
from html.parser import HTMLParser
from urllib.parse import urlencode
from urllib.request import Request, urlopen
from urllib.error import HTTPError, URLError


def read(url):
    with urlopen(Request(url, headers={"User-Agent":"F3-literature-audit/1.0"}), timeout=35) as r:
        return r.read()


class Headings(HTMLParser):
    def __init__(self):
        super().__init__()
        self.title = None
        self.math = 0
        self.headings = []

    def handle_starttag(self, tag, attrs):
        attr = dict(attrs)
        if 'ltx_title_theorem' in attr.get('class','').split():
            self.title = []
        if self.title is not None and tag=='math':
            self.math += 1
            self.title.append(attr.get('alttext',''))

    def handle_endtag(self, tag):
        if self.title is not None:
            if tag=='math':
                self.math -= 1
            if tag in ('h5','h6'):
                self.headings.append(' '.join(''.join(self.title).split()))
                self.title = None

    def handle_data(self, data):
        if self.title is not None and not self.math:
            self.title.append(data)


if __name__ == '__main__':
    html = read('https://arxiv.org/html/2602.17358v1')
    parser = Headings()
    parser.feed(html.decode())
    print("arXiv HTML SHA256",hashlib.sha256(html).hexdigest())
    print("arXiv PDF SHA256",hashlib.sha256(read('https://arxiv.org/pdf/2602.17358v1')).hexdigest())
    print("Numbered headings",*parser.headings,sep='\n')
    lookup='https://api.openalex.org/works/'
    record=json.loads(read(lookup+'https://doi.org/10.48550/arxiv.2602.17358'))
    work=record['id'].rsplit('/',1)[-1]
    print("OpenAlex", work, record['display_name'], record['cited_by_count'])
    url=lookup.rstrip('/')+'?'+urlencode({'filter':'cites:'+work,'per_page':100})
    data=json.loads(read(url))
    print("Forward-citation query",url,"total",data['meta']['count'])
    for entry in data['results']:
        print(entry['publication_date'], entry['display_name'], entry['doi'])
    s2='https://api.semanticscholar.org/graph/v1/paper/ARXIV:2602.17358/citations?fields=title,externalIds'
    try:
        print("Semantic Scholar",read(s2).decode())
    except (HTTPError, URLError) as e:
        print("Semantic Scholar unavailable",e)
