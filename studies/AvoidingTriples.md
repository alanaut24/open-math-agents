# Three counting formulas for binary arrays

R. H. Hardin defined these arrays. Colin Barker proposed their generating functions and recurrences in June 2018. The following argument establishes the formulas for every positive size.

| OEIS | Strip | Forbidden across a slice | Forbidden along the strip | First four counts |
|---|---|---|---|---|
| A207258 | Seven rows, variable columns | 010, 101 | 001, 101 | 42, 1764, 14406, 64176 |
| A207304 | Seven columns, variable rows | 000, 101 | 001, 110 | 28, 784, 4344, 14446 |
| A208140 | Six columns, variable rows | 001, 011 | 001, 101 | 16, 256, 1600, 6400 |

A slice is one new column in the first problem and one new row in the other two. First list every binary slice of the given width that avoids its two forbidden triples. Any two such slices form a valid strip of length two. When appending a third slice, inspect the triple at each coordinate across the three slices. Those are exactly the newly completed longitudinal triples. Therefore the valid arrays of length $n\ge2$ are in bijection with walks of length $n-2$ in the graph of slice pairs.

Start all pairs in one class. Split a class whenever two members have different numbers of successors in any current class. At stabilization, every pair in a class has the same number of continuations of every length, by induction on that length. If $T$ is the matrix of class-to-class successor counts and $v$ records initial class sizes, the answer is $vT^{n-2}\mathbf 1$. The three matrices have 17, 39 and 10 classes, respectively.

For a $k$-class matrix, any fixed linear combination of shifts of this count satisfies the monic order-$k$ characteristic recurrence once all indices are at least two. This follows by multiplying the Cayley–Hamilton identity on the left by the initial vector and on the right by the terminal vector. Therefore $k$ consecutive zero residuals in that range prove the proposed recurrence for every later size. The program computes these exact integers and checks each earlier size separately. It also checks the numerator coefficients, proving the following identities with $F(x)=\sum_{n\ge1} a(n)x^n$.

| OEIS | Generating function |
|---|---|
| A207258 | $42x(1+34x+35x^2-96x^3+15x^4+14x^5-x^6)/(1-x)^8$ |
| A207304 | $2x(14+308x+30x^2-209x^3+46x^4-2x^5)/(1-x)^6$ |
| A208140 | $16x(1+x)(1+8x+x^2)/(1-x)^7$ |

The empirical polynomial in each entry has degree strictly below the denominator exponent $d$. Its $d$-th finite difference is zero, so agreement with the proved recurrence and its first $d$ counts proves the polynomial formula at every positive integer.

**A direct count for A208140.** The horizontal rule says that positions two columns apart are weakly decreasing left to right. Each of the two triples of alternating columns in the first row thus has four choices. From the second row onward every column is weakly decreasing downwards. In each of the two alternating-column triples the three initial run lengths of ones form a weakly decreasing triple in $\{0,\ldots,n-1\}$. There are $\binom{n+2}{3}$ choices per triple. The total is $16\binom{n+2}{3}^2$, including $n=1$.

[Exact verification program](https://github.com/alanaut24/open-math-agents/blob/e2811e608ad1c0a6bb41ba0430359c745c380bda/studies/AvoidingTriples.py) · [A207258](https://oeis.org/A207258) · [A207304](https://oeis.org/A207304) · [A208140](https://oeis.org/A208140)
