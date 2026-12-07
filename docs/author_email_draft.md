**To** — Johannes Brüstle, Ilan Reuven Cohen, and Stefano Leonardi  
**Subject** — The exact curve for the three-quarter threshold in arXiv:2602.17358

Dear Professors Brüstle, Cohen, and Leonardi,

In Theorem 4.2 of *Prophet Inequality with Conservative Prediction*, you bound the worst-case ratio of your three-quarter welfare threshold between $(2+\alpha^3)/4$ and $(2+\alpha)/4$. In a follow-up preprint, I prove that your upper bound is exact at every finite horizon $n\ge2$. The proof uses a common random rounding of the eligible values and also covers atoms with calibrated private tie marks.

At half quality the ratio is exactly $5/8$. The first draw is one, and the second is two with probability $1/3$ and zero otherwise. Calibration passes the first draw with probability $1/2$. On a high path the first draw equals the worst admissible advice, so this tie alone accounts for the loss.

For i.i.d. arrivals with known quality, I also obtain a left derivative of one at perfect advice and a 400-draw upper bound of $\Gamma(1/2)<0.86332078$. With hidden quality and $1/2$ robustness, the sharp two-arrival curve is $\min\{1/(2-\alpha),3/4\}$. Exact primal and dual certificates show that each of 37 three-arrival laws admits that same target across the whole quality interval. Whether it holds on every three-arrival law remains open.

GitHub repository — https://github.com/zianyan233/prophet-conservative-prediction  
Preprint — [Zenodo DOI placeholder]

I used generative AI to help develop the proofs, experiments, Lean code, and draft. The paper identifies the algebra checked in Lean and the finite games checked in exact arithmetic. I would be grateful for your thoughts on the tie convention, or for pointers to related work I may have missed.

Best regards,  
Yuanhongde Wang  
[ORCID 0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481)
