# Checking the finite claims

Both checks need Python 3.10 or newer and only the standard library. From
the project root run

```sh
python3 -I -B verification/check_small.py
python3 -I -B verification/check_labelled.py
```

Each reconstructs the factor from the paper. The first uses its cost
formulas, the second uses the displayed matrices. The 14-bit word is a
pair of 7-bit words. In each, the three low bits form the first group.
In the 8-bit example the low bit is the distinguished bit and the seven
bits above it form the factor. Each array entry is a weight per word.

## Count rectangles

The short checker loops over the numbers of pinned ones and free sites in
each group. A weakly decreasing sequence of column thresholds specifies
an upper set. Multiplying by the binomial cell sizes gives the sums
used in Lemma 3. For the bit comparison the tested bit is removed from
the free counts before forming that rectangle. Empty and full events
are trivial. The expected numbers of comparisons, in lemma order, are
1,018, 190, and 1,208.

## Labelled cubes

The second checker does not identify words related by a permutation.
Each face is encoded by disjoint masks for the free bits and the fixed
ones. For a switched bit let the remaining configurations have slice
weights A and B at zero and one. Test the sum of

    B(x) sum(A) - A(x) sum(B)

over every nonempty proper upper set. Its maximum must be strictly
negative. For test 3 use the negative of the coefficient of the signed
change on the face. The required maximum is nonpositive, and strictly
negative on a positive-dimensional face containing the top.

Every nonempty proper upper set contains the top and excludes the bottom.
Fix those choices. Among the other words, connect a source to every
positive coefficient with capacity equal to that coefficient. Connect
each negative coefficient to the sink with capacity equal to its absolute
value. Add upward cover edges with capacity one greater than the sum of
positive interior coefficients. A minimum cut cannot cross a cover edge,
since selecting no interior words costs less. Its source side therefore
gives an upper set. Subtract the cut capacity from the positive interior
sum and add the top coefficient to get the maximum. The checker verifies
that the recovered set is closed and attains the flow bound.

The seven-bit cube has 2,187 faces. Of 5,103 free-bit choices on these
faces, 4,655 have a nonempty residual coordinate set. Test 2 covers all
5,103 choices. Test 3 includes 127 nontrivial faces containing the top.

## Final comparisons

Both programs check the ratio interval in Section 4 and all 16,384
fourteen-bit weights. The passage from the seven-bit tests to full
regression on fourteen bits uses the coupling lemma. The covariance
sign is tested directly. For eight bits both programs sum all 20,412
pair and conditioning tables, yielding 18,261 negative determinants,
2,151 zeros and no positives. All sign decisions use integers. Decimal
approximations are for display only.
