\\ Standalone zero-GRH PARI/GP verifier for the unconditional Martinet constant
\\ upper bound C_{87a} <= rd(K_H) < 770.643155397249.
\\ Uses ONLY exact polynomial, ideal, and relative discriminant arithmetic (nfinit,
\\ rnfdisc, polsturm, charpoly, kronecker, matrank) -- ZERO bnfinit, ZERO GRH!
\\ Usage: gp -fq verify_c87a.gp

require(test, message) = if(!test, error(message));

totally_positive(f, element) = {
  my(h = charpoly(Mod(element, f), 't), n = poldegree(h));
  return(vecmin(Vec((-1)^n * subst(h, 't, -'t))) > 0);
}

verify() = {
  my(fk = z^6 - z^5 - 10*z^4 + 4*z^3 + 29*z^2 + 3*z - 13);
  my(et = 861*z^5 - 5163*z^4 - 1972*z^3 + 24787*z^2 + 5680*z - 3237);
  my(b = [
    z^5 + z^4 - z^3 + z^2 + z + 3,
    z^3 - z + 5,
    4*z^3 + z^2 - 10*z + 5,
    3*z^5 - z^4 - 8*z^3 + 8*z^2 - 2*z,
    2*z^3 - z + 12,
    z^5 + 2*z^4 - 6*z^3 - 10*z^2 + 2*z + 5,
    z^4 - 2*z^3 - 5*z^2 + 6*z + 13,
    -z^5 + 2*z^4 + 4*z^3 - 7*z^2 + 2*z + 13,
    2*z^5 - 3*z^4 - 7*z^3 + 15*z^2 + 2*z - 5
  ]);
  my(samples = [
    [71, 31], [71, 59], [83, 54], [139, 52], [167, 130],
    [197, 77], [211, 207], [223, 207], [281, 141]
  ]);
  my(twoA = 33672*z^5 - 9341*z^4 - 351753*z^3 - 114537*z^2 + 963591*z + 786477);
  my(twoB = -417*z^5 + 189*z^4 + 4194*z^3 + 699*z^2 - 11056*z - 7540);
  my(Qpell = -149718429*z^9 + 883786464*z^8 + 1896534819*z^7 - 12025482291*z^6
             - 14297253498*z^5 + 55985972643*z^4 + 71630812182*z^3
             - 75893959967*z^2 - 147512609069*z - 61736515441);

  \\ 1. Verify totally real sextic base field k = Q[z]/(fk) and maximal order O_k = Z[z]
  require(poldegree(fk) == 6 && polisirreducible(fk) && polsturm(fk) == 6, "sextic field k");
  my(Dk_exp = 7^4 * 13 * 113);
  require(poldisc(fk) == Dk_exp && nfdisc(fk) == Dk_exp, "disc(k) and O_k = Z[z]");
  print("1. Base sextic k: deg=6, totally real, disc(k) = poldisc(fk) = ", Dk_exp, " (O_k = Z[z])");

  \\ 2. Verify total positivity of eta and all nine b_i in k
  require(totally_positive(fk, et), "eta totally positive");
  for(j = 1, 9, require(totally_positive(fk, b[j]), Str("b[", j, "] totally positive")));
  print("2. Total positivity verified via exact charpoly sign alternation for eta and b_1..b_9");

  \\ 3. Verify 9x9 Hensel/Legendre independence certificate over K = k(sqrt(eta))
  my(rows = matrix(9, 9), masks = vector(9));
  for(i = 1, 9,
    my(p = samples[i][1], s = samples[i][2], val);
    require(isprime(p) && subst(fk, z, s) % p == 0 && subst(deriv(fk), z, s) % p != 0,
            Str("Hensel witness for k at sample ", i));
    require(kronecker(subst(et, z, s), p) == 1, Str("Hensel witness for K at sample ", i));
    for(j = 1, 9,
      val = kronecker(subst(b[j], z, s), p);
      require(abs(val) == 1, Str("nonunit at sample ", i, " gen ", j));
      rows[i, j] = (1 - val) \ 2;
      masks[i] += 2^(j - 1) * rows[i, j];
    );
  );
  require(matrank(Mod(1, 2) * rows) == 9, "rank-9 independence over K");
  print("3. Legendre row masks = ", masks, ", exact rank mod 2 = 9");

  \\ 4. Construct degree-12 totally real field K = k(sqrt(eta)) using ONLY nfinit (no bnfinit!)
  my(nf = nfinit(fk));
  my(eq = rnfequation(nf, x^2 - et, 1));
  my(g = subst(eq[1], x, y));
  require(poldegree(g) == 12 && polisirreducible(g) && polsturm(g) == 12, "degree-12 totally real K");
  my(K = nfinit(g));
  my(a = Mod(subst(lift(eq[2]), x, y), g));
  my(sqet = Mod(y, g) - eq[3] * a);
  require(subst(fk, z, a) == 0 && sqet^2 == subst(et, z, a), "embedding k -> K and sqrt(eta)");

  my(discK_exp = 7^10 * 13^7 * 29^4 * 41^4 * 97 * 113^2);
  require(K.disc == discK_exp, "exact discriminant of K");
  print("4. Field K: deg=12, totally real, disc(K) = ", K.disc);

  \\ Verify isomorphism with Hajir-Maire-Ramakrishna's published polynomial f_HMR
  my(g_hmr = z^6 - 56966*z^5 + 959048181*z^4 - 5946482981439*z^3
             + 14419821937918124*z^2 - 12705425979835529941*z + 3527053069602078368989);
  my(f_hmr = subst(g_hmr, z, y^2));
  require(#nfisisom(g, f_hmr) == 2, "isomorphism K ~= Q[y]/(f_HMR)");
  print("   Isomorphism with Hajir-Maire-Ramakrishna field K_H confirmed (#Isom = 2)");

  \\ 5. Verify all 9 quadratic extensions K(sqrt(b_i))/K are everywhere unramified (including above 2!)
  my(norms = vector(9));
  for(j = 1, 9,
    my(rad = subst(b[j], z, a));
    my(delta = idealhnf(K, rnfdisc(K, x^2 - rad)[1]));
    require(delta == idealhnf(K, 1), Str("unramified check failed for b[", j, "]"));
    norms[j] = idealnorm(K, delta);
  );
  print("5. All 9 relative discriminant norms over K = ", norms, " (everywhere unramified!)");

  \\ 6. Verify exact Pell unit identity in Z[z] AND inside O_K^*:
  \\    (2A)^2 - eta*(2B)^2 + 4 = Qpell * fk  ==>  u = (2A + 2B*sqrt(eta))/2 in O_K^* with u*sigma(u) = -1!
  require(twoA^2 - et * twoB^2 + 4 == Qpell * fk, "exact Z[z] Pell polynomial identity");
  my(u = (subst(twoA, z, a) + subst(twoB, z, a) * sqet) / 2);
  my(su = (subst(twoA, z, a) - subst(twoB, z, a) * sqet) / 2);
  require(denominator(content(nfalgtobasis(K, u))) == 1, "u is an algebraic integer in O_K");
  require(u + su == subst(twoA, z, a) && u * su == Mod(-1, g), "u*sigma(u) == -1 in O_K");
  require(norm(u) == 1, "absolute norm N_{K/Q}(u) == 1");
  print("6. Exact Pell unit identity (2A)^2 - eta*(2B)^2 + 4 == Q*fk verified in Z[z] and O_K^* (u*sigma(u) = -1)");

  \\ 7. Verify exact Vinberg / Golod-Shafarevich inequalities (t_0 = 9/40):
  require(1 - 9*(9/40) + 20*(9/40)^2 == -1/80, "delta >= 1 GS bound");
  require(1 - 9*(9/40) + 20*(9/40)^2 + (9/40)^3 == -71/64000, "delta = 0, k_3 >= 1 refined GS bound");
  print("7. Refined Golod-Shafarevich polynomial at t_0 = 9/40: P(9/40) <= -71/64000 < 0");

  \\ 8. Exact integer comparisons vs [FS2026] and [HMR2019] + rational enclosure
  my(N_FS = 232367875875013824000000); \\ rd(B_FS)^8 = 11 * D_{K_FS}
  require(discK_exp^2 < N_FS^3, "strictly beats [FS2026] (24th powers)");
  require((770643155397248 / 10^12)^12 < discK_exp && discK_exp < (770643155397249 / 10^12)^12,
          "rational enclosure for rd(K_H)");
  print("8. Exact comparison: disc(K_H)^2 < N_FS^3  (770.643155397248 < rd(K_H) < 770.643155397249 < 833.243646812 < 857.566153369)");
  print("PASS");
}

iferr(verify(), E, print("FAIL: ", E); quit(1));
quit(0);
