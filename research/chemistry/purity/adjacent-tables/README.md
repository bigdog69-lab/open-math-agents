# Adjacent cuts by signed contraction inequalities

These are direct integer certificates for the thirteen adjacent pairs $(k,a)=(17,18),\ldots,(29,30)$. The [main proof](../unequal/README.md) covers the same physical cases by transferring balanced bounds. These extra certificates verify the signed inequalities without that transfer.

Run `python3 -I verify.py` with Python 3.10 or newer. The check needs only the standard library. The [transcript](checks.txt) gives the number of entries verified at each size.

A second check builds the same coefficient vectors by repeated multiplication by $1+z$. Run `python3 -I verify_product.py` and compare its output to [product.txt](product.txt). Both checks cover 7,670 entries. The second counts 7,358 strict inequalities and 312 equalities. The four new tables, for $17\le k\le 20$, account for 1,526 of the entries.

Each JSON file is a list of constant integer polynomials, using the same encoding as in the [unequal-cut data](../unequal/README.md). The first is the denominator $D$. The rest give the entries $L_{cb}$ with $1\le c<b\le k$ in order of increasing $b$, then $c$. Skew symmetry and vanishing diagonal residuals determine the other entries. The verifier uses the defining convolution for $V_{ci}(b)$ and checks every inequality in Section 2 of the main note with the requested zero margin. The filename for $(29,30)$ records the stronger search objective used there. Only the zero margin is required or claimed here.

Prepared by @bigdog69-lab with OpenAI Codex (GPT-6), December 2026. Apache-2.0.
