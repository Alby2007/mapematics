import PsiQ2.GeneralQ.GeneralIndex
import PsiQ2.GeneralQ.JOne

/-!
# The transition at arbitrary index

Uniform shifted-polynomial certificates comparing the Sophie Germain pair curve
with the best family-A progression value.  The positive-coefficient numerators
are written in nested Horner form; this is mathematically the expanded
certificate but avoids the elaboration cost of hundreds of power monomials.
-/

namespace PsiQ2

/-- Positivity of the natural sufficiency endpoint. -/
lemma suffEndpoint_cast (k q : ℕ) (_hk2 : 2 ≤ k) (hq3k : 3 * k ≤ q) :
    (((k * q + 2 - 2 * k ^ 2 : ℕ) : ℚ)) =
      (k : ℚ) * (q : ℚ) - 2 * (k : ℚ) ^ 2 + 2 := by
  have h23 : 2 * k ^ 2 ≤ 3 * k ^ 2 :=
    Nat.mul_le_mul_right (k ^ 2) (by norm_num : 2 ≤ 3)
  have hm := Nat.mul_le_mul_left k hq3k
  have h3le : 3 * k ^ 2 ≤ k * q := by
    calc
      3 * k ^ 2 = k * (3 * k) := by ring
      _ ≤ k * q := hm
  have hle : 2 * k ^ 2 ≤ k * q + 2 := by omega
  rw [Nat.cast_sub hle]
  push_cast
  ring

/-- Positivity of the natural necessity endpoint. -/
lemma necEndpoint_cast (k q : ℕ) (hk2 : 2 ≤ k) (hq4 : 4 * k ^ 3 ≤ q) :
    (((k * q + 3 - 2 * k ^ 2 : ℕ) : ℚ)) =
      (k : ℚ) * (q : ℚ) - 2 * (k : ℚ) ^ 2 + 3 := by
  have hsq4 : 4 ≤ k ^ 2 := by
    have hm := Nat.mul_le_mul hk2 hk2
    nlinarith
  have hbase : 2 ≤ 4 * k ^ 2 := by omega
  have hmul := Nat.mul_le_mul_right k hbase
  have hrew : 4 * k ^ 2 * k = 4 * k ^ 3 := by ring
  have h2k_le : 2 * k ≤ q := by
    have h2k4 : 2 * k ≤ 4 * k ^ 3 := by
      calc
        2 * k ≤ 4 * k ^ 2 * k := hmul
        _ = 4 * k ^ 3 := hrew
    exact h2k4.trans hq4
  have hmulq := Nat.mul_le_mul_left k h2k_le
  have h2le : 2 * k ^ 2 ≤ k * q := by
    calc
      2 * k ^ 2 = k * (2 * k) := by ring
      _ ≤ k * q := hmulq
  have hle : 2 * k ^ 2 ≤ k * q + 3 := by omega
  rw [Nat.cast_sub hle]
  push_cast
  ring


/-- Positive-coefficient numerator of the sufficiency certificate. -/
theorem transitionSufficiencyNumerator_pos {ss tt : ℚ}
    (hs0 : 0 ≤ ss) (ht0 : 0 ≤ tt) :
    0 < ((143151840 + tt * (872644320 + tt * (2468148912 + tt * (4304487184 + tt * (5183909000 + tt * (4570344728 + tt * (3048053356 + tt * (1565000744 + tt * (622716452 + tt * (191405916 + tt * (44810148 + tt * (7760520 + tt * (941400 + tt * (71712 + tt * 2592)))))))))))))) + ss * ((235298304 + tt * (1361563632 + tt * (3634179936 + tt * (5940165472 + tt * (6649538368 + tt * (5394841420 + tt * (3270009500 + tt * (1502096860 + tt * (523824940 + tt * (137198728 + tt * (26276208 + tt * (3490104 + tt * (288576 + tt * 11232))))))))))))) + ss * ((163318752 + tt * (891342768 + tt * (2228193144 + tt * (3382916776 + tt * (3482443212 + tt * (2566191944 + tt * (1390725100 + tt * (559509584 + tt * (166130324 + tt * (35560776 + tt * (5216504 + tt * (471456 + tt * 19872)))))))))))) + ss * ((62038208 + tt * (316937728 + tt * (735257152 + tt * (1025412148 + tt * (957586736 + tt * (630085608 + tt * (298654760 + tt * (102150520 + tt * (24746608 + tt * (4049432 + tt * (403264 + tt * 18528))))))))))) + ss * ((13932512 + tt * (66040688 + tt * (140613992 + tt * (177668832 + tt * (147911500 + tt * (84962076 + tt * (34165580 + tt * (9512408 + tt * (1757192 + tt * (194656 + tt * 9824)))))))))) + ss * ((1851184 + tt * (8057968 + tt * (15537460 + tt * (17481596 + tt * (12683964 + tt * (6168536 + tt * (2014416 + tt * (426536 + tt * (53184 + tt * 2976))))))))) + ss * ((134864 + tt * (532592 + tt * (914756 + tt * (896312 + tt * (549756 + tt * (216664 + tt * (53672 + tt * (7648 + tt * 480)))))))) + ss * (4160 + tt * (14688 + tt * (22000 + tt * (18216 + tt * (9040 + tt * (2696 + tt * (448 + tt * 32)))))))))))))) := by
  positivity

/-- Positive-coefficient numerator of the necessity certificate. -/
theorem transitionNecessityNumerator_pos {ss tt : ℚ}
    (hs0 : 0 ≤ ss) (ht0 : 0 ≤ tt) :
    0 < ((14004359868856 + tt * (175445851530080 + tt * (1058865547180088 + tt * (4097683152450208 + tt * (11417747660858720 + tt * (24385318119075744 + tt * (41492964077475232 + tt * (57721198396023168 + tt * (66842580009317696 + tt * (65274386010094464 + tt * (54255250022326912 + tt * (38636632193459968 + tt * (23676274224979200 + tt * (12516223453343232 + tt * (5712620959172608 + tt * (2249296036502528 + tt * (762114130125824 + tt * (221237108551680 + tt * (54664960839680 + tt * (11390153248768 + tt * (1975578468352 + tt * (280120672256 + tt * (31640502272 + tt * (2738847744 + tt * (170655744 + tt * (6815744 + tt * 131072)))))))))))))))))))))))))) + ss * ((6563860824368 + tt * (77760434815636 + tt * (444353822536776 + tt * (1630008520845280 + tt * (4309240090063664 + tt * (8737978008085968 + tt * (14121215907929696 + tt * (18656460230411968 + tt * (20507841065295104 + tt * (18989756291772992 + tt * (14941296995805312 + tt * (10047495747993088 + tt * (5795107902217728 + tt * (2871235606066176 + tt * (1221651850546176 + tt * (445416125565952 + tt * (138591393252352 + tt * (36566641809408 + tt * (8106362744832 + tt * (1490659467264 + tt * (223317262336 + tt * (26561642496 + tt * (2413199360 + tt * (157319168 + tt * (6553600 + tt * 131072))))))))))))))))))))))))) + ss * ((1078284996800 + tt * (11482192986972 + tt * (58671376394964 + tt * (191290770590848 + tt * (446368327764472 + tt * (792584813517216 + tt * (1111562712556496 + tt * (1261493539253088 + tt * (1177485805409600 + tt * (913816297796480 + tt * (593724741862784 + tt * (324152801033984 + tt * (148857752654848 + tt * (57402143424000 + tt * (18505624374272 + tt * (4950086809600 + tt * (1086064419840 + tt * (192176191488 + tt * (26751967232 + tt * (2820947968 + tt * (211820544 + tt * (10092544 + tt * 229376)))))))))))))))))))))) + ss * ((91581123168 + tt * (851607919828 + tt * (3771805530308 + tt * (10568784327172 + tt * (20990277947448 + tt * (31374228228608 + tt * (36577356813920 + tt * (34016734729600 + tt * (25594839310656 + tt * (15710321795840 + tt * (7895563718016 + tt * (3247660992256 + tt * (1088439643648 + tt * (294538908672 + tt * (63402135552 + tt * (10607050752 + tt * (1329731584 + tt * (117557248 + tt * (6537216 + tt * 172032))))))))))))))))))) + ss * ((4590545248 + tt * (36194406060 + tt * (134528983260 + tt * (312578209116 + tt * (507690229444 + tt * (610682503584 + tt * (562302578608 + tt * (404002961488 + tt * (228757227936 + tt * (102363938624 + tt * (36062451776 + tt * (9893402240 + tt * (2071388160 + tt * (319897600 + tt * (34362880 + tt * (2293760 + tt * 71680)))))))))))))))) + ss * ((141884072 + tt * (913242244 + tt * (2729152016 + tt * (5006681380 + tt * (6282728100 + tt * (5688486008 + tt * (3819453424 + tt * (1923944544 + tt * (726560256 + tt * (203053696 + tt * (40804736 + tt * (5582208 + tt * (465920 + tt * 17920))))))))))))) + ss * ((2670048 + tt * (13267040 + tt * (29852904 + tt * (39971888 + tt * (35204572 + tt * (21278376 + tt * (8927904 + tt * (2565440 + tt * (482912 + tt * (53760 + tt * 2688)))))))))) + ss * ((28160 + tt * (98240 + tt * (147808 + tt * (123888 + tt * (62312 + tt * (18776 + tt * (3136 + tt * 224))))))) + ss * (128 + tt * (256 + tt * (192 + tt * (64 + tt * 8)))))))))))) := by
  positivity

/-- The uniform two-variable suff certificate, written in Horner form. -/
theorem transitionSufficiency_fraction_identity (ss tt kk x y : ℚ)
    (hkcast : kk = tt + 2)
    (hqcast : x = 3 * (tt + 2) + ss)
    (hydef : y = kk * x - 2 * kk ^ 2 + 2)
    (hkpos : 0 < kk) (hxpos : 0 < x) :
    (2 * y ^ 3 + 3 * y ^ 2 + y + 1) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) -
      (4 * kk ^ 2 * x ^ 2 * (x ^ 2 - x + 1) +
        (2 * kk * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) /
        ((4 * kk ^ 2 * x ^ 2 + 2 * kk * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) =
      (((143151840 + tt * (872644320 + tt * (2468148912 + tt * (4304487184 + tt * (5183909000 + tt * (4570344728 + tt * (3048053356 + tt * (1565000744 + tt * (622716452 + tt * (191405916 + tt * (44810148 + tt * (7760520 + tt * (941400 + tt * (71712 + tt * 2592)))))))))))))) + ss * ((235298304 + tt * (1361563632 + tt * (3634179936 + tt * (5940165472 + tt * (6649538368 + tt * (5394841420 + tt * (3270009500 + tt * (1502096860 + tt * (523824940 + tt * (137198728 + tt * (26276208 + tt * (3490104 + tt * (288576 + tt * 11232))))))))))))) + ss * ((163318752 + tt * (891342768 + tt * (2228193144 + tt * (3382916776 + tt * (3482443212 + tt * (2566191944 + tt * (1390725100 + tt * (559509584 + tt * (166130324 + tt * (35560776 + tt * (5216504 + tt * (471456 + tt * 19872)))))))))))) + ss * ((62038208 + tt * (316937728 + tt * (735257152 + tt * (1025412148 + tt * (957586736 + tt * (630085608 + tt * (298654760 + tt * (102150520 + tt * (24746608 + tt * (4049432 + tt * (403264 + tt * 18528))))))))))) + ss * ((13932512 + tt * (66040688 + tt * (140613992 + tt * (177668832 + tt * (147911500 + tt * (84962076 + tt * (34165580 + tt * (9512408 + tt * (1757192 + tt * (194656 + tt * 9824)))))))))) + ss * ((1851184 + tt * (8057968 + tt * (15537460 + tt * (17481596 + tt * (12683964 + tt * (6168536 + tt * (2014416 + tt * (426536 + tt * (53184 + tt * 2976))))))))) + ss * ((134864 + tt * (532592 + tt * (914756 + tt * (896312 + tt * (549756 + tt * (216664 + tt * (53672 + tt * (7648 + tt * 480)))))))) + ss * (4160 + tt * (14688 + tt * (22000 + tt * (18216 + tt * (9040 + tt * (2696 + tt * (448 + tt * 32))))))))))))))) /
        (((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) *
          ((4 * kk ^ 2 * x ^ 2 + 2 * kk * x + 1) *
        (x ^ 4 - x ^ 3 + x ^ 2 - x + 1))) := by
  have hS1pos : 0 < y ^ 2 - y + 1 := by nlinarith [sq_nonneg (y - 1 / 2)]
  have hS2pos : 0 < 4 * y ^ 2 + 2 * y + 1 := by nlinarith [sq_nonneg (2 * y + 1 / 2)]
  have hA1pos : 0 < 4 * kk ^ 2 * x ^ 2 + 2 * kk * x + 1 := by positivity
  have hA2pos : 0 < x ^ 4 - x ^ 3 + x ^ 2 - x + 1 := by
    nlinarith [sq_nonneg (x ^ 2 - x), sq_nonneg (x - 1)]
  have hSdenne : (y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1) ≠ 0 :=
    mul_ne_zero (ne_of_gt hS1pos) (ne_of_gt hS2pos)
  have hAdenne : (4 * kk ^ 2 * x ^ 2 + 2 * kk * x + 1) *
        (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) ≠ 0 :=
    mul_ne_zero (ne_of_gt hA1pos) (ne_of_gt hA2pos)
  rw [div_sub_div _ _ hSdenne hAdenne]
  congr 1
  rw [hydef, hkcast, hqcast]
  ring

/-- The uniform two-variable nec certificate, written in Horner form. -/
theorem transitionNecessity_fraction_identity (ss tt kk x y : ℚ)
    (hkcast : kk = tt + 2)
    (hqcast : x = 4 * (tt + 2) ^ 3 + ss)
    (hydef : y = kk * x - 2 * kk ^ 2 + 3)
    (hkpos : 0 < kk) (hxpos : 0 < x) :
    (4 * kk ^ 2 * x ^ 2 * (x ^ 2 - x + 1) +
        (2 * kk * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) /
        ((4 * kk ^ 2 * x ^ 2 + 2 * kk * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) -
      (2 * y ^ 3 + 3 * y ^ 2 + y + 1) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) =
      (((14004359868856 + tt * (175445851530080 + tt * (1058865547180088 + tt * (4097683152450208 + tt * (11417747660858720 + tt * (24385318119075744 + tt * (41492964077475232 + tt * (57721198396023168 + tt * (66842580009317696 + tt * (65274386010094464 + tt * (54255250022326912 + tt * (38636632193459968 + tt * (23676274224979200 + tt * (12516223453343232 + tt * (5712620959172608 + tt * (2249296036502528 + tt * (762114130125824 + tt * (221237108551680 + tt * (54664960839680 + tt * (11390153248768 + tt * (1975578468352 + tt * (280120672256 + tt * (31640502272 + tt * (2738847744 + tt * (170655744 + tt * (6815744 + tt * 131072)))))))))))))))))))))))))) + ss * ((6563860824368 + tt * (77760434815636 + tt * (444353822536776 + tt * (1630008520845280 + tt * (4309240090063664 + tt * (8737978008085968 + tt * (14121215907929696 + tt * (18656460230411968 + tt * (20507841065295104 + tt * (18989756291772992 + tt * (14941296995805312 + tt * (10047495747993088 + tt * (5795107902217728 + tt * (2871235606066176 + tt * (1221651850546176 + tt * (445416125565952 + tt * (138591393252352 + tt * (36566641809408 + tt * (8106362744832 + tt * (1490659467264 + tt * (223317262336 + tt * (26561642496 + tt * (2413199360 + tt * (157319168 + tt * (6553600 + tt * 131072))))))))))))))))))))))))) + ss * ((1078284996800 + tt * (11482192986972 + tt * (58671376394964 + tt * (191290770590848 + tt * (446368327764472 + tt * (792584813517216 + tt * (1111562712556496 + tt * (1261493539253088 + tt * (1177485805409600 + tt * (913816297796480 + tt * (593724741862784 + tt * (324152801033984 + tt * (148857752654848 + tt * (57402143424000 + tt * (18505624374272 + tt * (4950086809600 + tt * (1086064419840 + tt * (192176191488 + tt * (26751967232 + tt * (2820947968 + tt * (211820544 + tt * (10092544 + tt * 229376)))))))))))))))))))))) + ss * ((91581123168 + tt * (851607919828 + tt * (3771805530308 + tt * (10568784327172 + tt * (20990277947448 + tt * (31374228228608 + tt * (36577356813920 + tt * (34016734729600 + tt * (25594839310656 + tt * (15710321795840 + tt * (7895563718016 + tt * (3247660992256 + tt * (1088439643648 + tt * (294538908672 + tt * (63402135552 + tt * (10607050752 + tt * (1329731584 + tt * (117557248 + tt * (6537216 + tt * 172032))))))))))))))))))) + ss * ((4590545248 + tt * (36194406060 + tt * (134528983260 + tt * (312578209116 + tt * (507690229444 + tt * (610682503584 + tt * (562302578608 + tt * (404002961488 + tt * (228757227936 + tt * (102363938624 + tt * (36062451776 + tt * (9893402240 + tt * (2071388160 + tt * (319897600 + tt * (34362880 + tt * (2293760 + tt * 71680)))))))))))))))) + ss * ((141884072 + tt * (913242244 + tt * (2729152016 + tt * (5006681380 + tt * (6282728100 + tt * (5688486008 + tt * (3819453424 + tt * (1923944544 + tt * (726560256 + tt * (203053696 + tt * (40804736 + tt * (5582208 + tt * (465920 + tt * 17920))))))))))))) + ss * ((2670048 + tt * (13267040 + tt * (29852904 + tt * (39971888 + tt * (35204572 + tt * (21278376 + tt * (8927904 + tt * (2565440 + tt * (482912 + tt * (53760 + tt * 2688)))))))))) + ss * ((28160 + tt * (98240 + tt * (147808 + tt * (123888 + tt * (62312 + tt * (18776 + tt * (3136 + tt * 224))))))) + ss * (128 + tt * (256 + tt * (192 + tt * (64 + tt * 8))))))))))))) /
        (((4 * kk ^ 2 * x ^ 2 + 2 * kk * x + 1) *
        (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) *
          ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1))) := by
  have hS1pos : 0 < y ^ 2 - y + 1 := by nlinarith [sq_nonneg (y - 1 / 2)]
  have hS2pos : 0 < 4 * y ^ 2 + 2 * y + 1 := by nlinarith [sq_nonneg (2 * y + 1 / 2)]
  have hA1pos : 0 < 4 * kk ^ 2 * x ^ 2 + 2 * kk * x + 1 := by positivity
  have hA2pos : 0 < x ^ 4 - x ^ 3 + x ^ 2 - x + 1 := by
    nlinarith [sq_nonneg (x ^ 2 - x), sq_nonneg (x - 1)]
  have hSdenne : (y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1) ≠ 0 :=
    mul_ne_zero (ne_of_gt hS1pos) (ne_of_gt hS2pos)
  have hAdenne : (4 * kk ^ 2 * x ^ 2 + 2 * kk * x + 1) *
        (x ^ 4 - x ^ 3 + x ^ 2 - x + 1) ≠ 0 :=
    mul_ne_zero (ne_of_gt hA1pos) (ne_of_gt hA2pos)
  rw [div_sub_div _ _ hAdenne hSdenne]
  congr 1
  rw [hydef, hkcast, hqcast]
  ring


/-- At the sufficiency endpoint, the Sophie Germain pair curve is strictly above
the family-A progression value. -/
theorem sgPairCurve_suff_endpoint_gt_qConfig {q k : ℕ}
    (hq : q.Prime) (hk2 : 2 ≤ k) (hq3k : 3 * k ≤ q)
    (hp : (2 * k * q + 1).Prime) :
    qConfigValue q (2 * k * q + 1) <
      sgPairCurve (((k * q + 2 - 2 * k ^ 2 : ℕ) : ℚ)) := by
  rw [qConfigValue_progression_closed_form hq hp]
  rw [sgPairCurve, suffEndpoint_cast k q hk2 hq3k]
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk2
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hq3k
  set kk : ℚ := (k : ℚ)
  set x : ℚ := (q : ℚ)
  set tt : ℚ := (t : ℚ)
  set ss : ℚ := (s : ℚ)
  have hkcast : kk = tt + 2 := by
    dsimp [kk, tt]
    rw [ht]
    push_cast
    ring
  have hqcast0 : x = 3 * kk + ss := by
    dsimp [x, ss, kk]
    rw [hs]
    push_cast
    ring
  have hqcast : x = 3 * (tt + 2) + ss := by
    rw [hkcast] at hqcast0
    exact hqcast0
  have ht0 : 0 ≤ tt := by
    dsimp [tt]
    exact_mod_cast Nat.zero_le t
  have hs0 : 0 ≤ ss := by
    dsimp [ss]
    exact_mod_cast Nat.zero_le s
  have hkpos : 0 < kk := by
    rw [hkcast]
    positivity
  have hxpos : 0 < x := by
    dsimp [x]
    exact_mod_cast hq.pos
  set y : ℚ := kk * x - 2 * kk ^ 2 + 2 with hydef
  have hS1pos : 0 < y ^ 2 - y + 1 := by nlinarith [sq_nonneg (y - 1 / 2)]
  have hS2pos : 0 < 4 * y ^ 2 + 2 * y + 1 := by nlinarith [sq_nonneg (2 * y + 1 / 2)]
  have hA1pos : 0 < 4 * kk ^ 2 * x ^ 2 + 2 * kk * x + 1 := by positivity
  have hA2pos : 0 < x ^ 4 - x ^ 3 + x ^ 2 - x + 1 := by
    nlinarith [sq_nonneg (x ^ 2 - x), sq_nonneg (x - 1)]
  have hdenpos : 0 < ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) * ((4 * kk ^ 2 * x ^ 2 + 2 * kk * x + 1) *
        (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) := by positivity
  have hdiff := transitionSufficiency_fraction_identity ss tt kk x y hkcast hqcast hydef hkpos hxpos
  have hnumpos := transitionSufficiencyNumerator_pos hs0 ht0
  have hfracpos : 0 < (2 * y ^ 3 + 3 * y ^ 2 + y + 1) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) -
      (4 * kk ^ 2 * x ^ 2 * (x ^ 2 - x + 1) +
        (2 * kk * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) /
        ((4 * kk ^ 2 * x ^ 2 + 2 * kk * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) := by
    rw [hdiff]
    exact div_pos hnumpos hdenpos
  exact sub_pos.mp hfracpos



/-- At the necessity endpoint, the Sophie Germain pair curve is strictly below
the family-A progression value. -/
theorem sgPairCurve_nec_endpoint_lt_qConfig {q k : ℕ}
    (hq : q.Prime) (hk2 : 2 ≤ k) (hq4 : 4 * k ^ 3 ≤ q)
    (hp : (2 * k * q + 1).Prime) :
    sgPairCurve (((k * q + 3 - 2 * k ^ 2 : ℕ) : ℚ)) <
      qConfigValue q (2 * k * q + 1) := by
  rw [qConfigValue_progression_closed_form hq hp]
  rw [sgPairCurve, necEndpoint_cast k q hk2 hq4]
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk2
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hq4
  set kk : ℚ := (k : ℚ)
  set x : ℚ := (q : ℚ)
  set tt : ℚ := (t : ℚ)
  set ss : ℚ := (s : ℚ)
  have hkcast : kk = tt + 2 := by
    dsimp [kk, tt]
    rw [ht]
    push_cast
    ring
  have hqcast0 : x = 4 * kk ^ 3 + ss := by
    dsimp [x, ss, kk]
    rw [hs]
    push_cast
    ring
  have hqcast : x = 4 * (tt + 2) ^ 3 + ss := by
    rw [hkcast] at hqcast0
    exact hqcast0
  have ht0 : 0 ≤ tt := by
    dsimp [tt]
    exact_mod_cast Nat.zero_le t
  have hs0 : 0 ≤ ss := by
    dsimp [ss]
    exact_mod_cast Nat.zero_le s
  have hkpos : 0 < kk := by
    rw [hkcast]
    positivity
  have hxpos : 0 < x := by
    dsimp [x]
    exact_mod_cast hq.pos
  set y : ℚ := kk * x - 2 * kk ^ 2 + 3 with hydef
  have hS1pos : 0 < y ^ 2 - y + 1 := by nlinarith [sq_nonneg (y - 1 / 2)]
  have hS2pos : 0 < 4 * y ^ 2 + 2 * y + 1 := by nlinarith [sq_nonneg (2 * y + 1 / 2)]
  have hA1pos : 0 < 4 * kk ^ 2 * x ^ 2 + 2 * kk * x + 1 := by positivity
  have hA2pos : 0 < x ^ 4 - x ^ 3 + x ^ 2 - x + 1 := by
    nlinarith [sq_nonneg (x ^ 2 - x), sq_nonneg (x - 1)]
  have hdenpos : 0 < ((4 * kk ^ 2 * x ^ 2 + 2 * kk * x + 1) *
        (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) * ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) := by positivity
  have hdiff := transitionNecessity_fraction_identity ss tt kk x y hkcast hqcast hydef hkpos hxpos
  have hnumpos := transitionNecessityNumerator_pos hs0 ht0
  have hfracpos : 0 < (4 * kk ^ 2 * x ^ 2 * (x ^ 2 - x + 1) +
        (2 * kk * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) /
        ((4 * kk ^ 2 * x ^ 2 + 2 * kk * x + 1) *
          (x ^ 4 - x ^ 3 + x ^ 2 - x + 1)) -
      (2 * y ^ 3 + 3 * y ^ 2 + y + 1) /
        ((y ^ 2 - y + 1) * (4 * y ^ 2 + 2 * y + 1)) := by
    rw [hdiff]
    exact div_pos hnumpos hdenpos
  exact sub_pos.mp hfracpos





/-- The shifted sufficiency cutoff, written without the truncated subtraction
in its endpoint form. -/
lemma transition_suff_endpoint_eq (k q : ℕ) (hk : 2 ≤ k) :
    k*q - 2*(k^2-1) = k*q+2 - 2*k^2 := by
  have hA : 2*(k^2-1) = 2*k^2 - 2 := by
    rw [Nat.mul_sub]
  rw [hA]
  have h2 : 2 ≤ 2*k^2 := by
    have hsq4 : 4 ≤ k ^ 2 := by
      have hm := Nat.mul_le_mul hk hk
      nlinarith
    omega
  exact (show k*q - (2*k^2 - 2) = k*q + 2 - 2*k^2 from by omega)

/-- The linear consequence of the cubic largeness hypothesis. -/
lemma two_mul_sq_le_mul_of_index_large {k q : ℕ}
    (hk2 : 2 ≤ k) (hq4 : 4*k^3 ≤ q) :
    2 * k ^ 2 ≤ k * q := by
  have hbase : 2 ≤ 4 * k ^ 2 := by
    have hsq4 : 4 ≤ k ^ 2 := by
      have hm := Nat.mul_le_mul hk2 hk2
      nlinarith
    omega
  have hmul := Nat.mul_le_mul_right k hbase
  have hrew : 4 * k ^ 2 * k = 4 * k ^ 3 := by ring
  have h2k_le : 2 * k ≤ q := by
    have h2k4 : 2 * k ≤ 4 * k ^ 3 := by
      calc
        2 * k ≤ 4 * k ^ 2 * k := hmul
        _ = 4 * k ^ 3 := hrew
    exact h2k4.trans hq4
  have hmulq := Nat.mul_le_mul_left k h2k_le
  calc
    2 * k ^ 2 = k * (2 * k) := by ring
    _ ≤ k * q := hmulq

/-- The necessity endpoint is positive in the large-`q` range. -/
lemma necEndpoint_pos {k q : ℕ} (hk2 : 2 ≤ k) (hq4 : 4*k^3 ≤ q) :
    0 < k*q+3 - 2*k^2 := by
  have h2le := two_mul_sq_le_mul_of_index_large hk2 hq4
  omega

/-- The necessity endpoint is the successor of the sufficiency cutoff in the
large-`q` range. -/
lemma transition_nec_endpoint_succ_eq (k q : ℕ)
    (hk2 : 2 ≤ k) (hq4 : 4*k^3 ≤ q) :
    k*q+3 - 2*k^2 = (k*q - 2*(k^2-1)) + 1 := by
  have h2le := two_mul_sq_le_mul_of_index_large hk2 hq4
  rw [transition_suff_endpoint_eq k q hk2]
  omega

/-- The input form of the necessity cutoff agrees with its positive endpoint
form in the large-`q` range. -/
lemma transition_nec_endpoint_input_eq (k q : ℕ)
    (hk2 : 2 ≤ k) (hq4 : 4*k^3 ≤ q) :
    k*q - 2*k^2 + 3 = k*q+3 - 2*k^2 := by
  have h2le := two_mul_sq_le_mul_of_index_large hk2 hq4
  omega

/-- Sophie Germain pairs at or below the uniform sufficiency cutoff beat the
index-`k` family-A progression value. -/
theorem sg_pair_gt_familyA_of_le {q k ℓ : ℕ}
    (hq : q.Prime) (hk2 : 2 ≤ k) (hq3k : 3 * k ≤ q)
    (hp : (2 * k * q + 1).Prime)
    (hℓ : ℓ.Prime) (hpℓ : (2 * ℓ + 1).Prime)
    (hle : ℓ ≤ k*q - 2*(k^2-1)) :
    qConfigValue q (2 * k * q + 1) < sgConfigValue ℓ (2 * ℓ + 1) := by
  have hleI : ℓ ≤ k*q+2 - 2*k^2 := by
    simpa [transition_suff_endpoint_eq k q hk2] using hle
  have hmono : sgPairCurve ((k*q+2 - 2*k^2 : ℕ) : ℚ) ≤ sgPairCurve ℓ :=
    sgPairCurve_antitone hℓ.pos hleI
  have hend := sgPairCurve_suff_endpoint_gt_qConfig hq hk2 hq3k hp
  have hclosed : sgConfigValue ℓ (2 * ℓ + 1) = sgPairCurve ℓ :=
    sgConfigValue_two_mul_add_one_closed_form hℓ hpℓ
  rw [hclosed]
  exact lt_of_lt_of_le hend hmono

/-- Sophie Germain pairs at or above the uniform necessity cutoff lose to the
index-`k` family-A progression value. -/
theorem sg_pair_lt_familyA_of_ge {q k ℓ : ℕ}
    (hq : q.Prime) (hk2 : 2 ≤ k) (hq4 : 4 * k ^ 3 ≤ q)
    (hp : (2 * k * q + 1).Prime)
    (hℓ : ℓ.Prime) (hpℓ : (2 * ℓ + 1).Prime)
    (hge : k*q - 2*k^2 + 3 ≤ ℓ) :
    sgConfigValue ℓ (2 * ℓ + 1) < qConfigValue q (2 * k * q + 1) := by
  have hgeI : k*q+3 - 2*k^2 ≤ ℓ := by
    simpa [transition_nec_endpoint_input_eq k q hk2 hq4] using hge
  have hmono : sgPairCurve ℓ ≤ sgPairCurve ((k*q+3 - 2*k^2 : ℕ) : ℚ) :=
    sgPairCurve_antitone (necEndpoint_pos hk2 hq4) hgeI
  have hend := sgPairCurve_nec_endpoint_lt_qConfig hq hk2 hq4 hp
  have hclosed : sgConfigValue ℓ (2 * ℓ + 1) = sgPairCurve ℓ :=
    sgConfigValue_two_mul_add_one_closed_form hℓ hpℓ
  rw [hclosed]
  exact lt_of_le_of_lt hmono hend


lemma three_mul_le_of_index_large {k q : ℕ}
    (hk2 : 2 ≤ k) (hq4 : 4*k^3 ≤ q) : 3*k ≤ q := by
  have hk1 : 1 ≤ k := by omega
  have hsq : 1 ≤ k^2 := by
    have hm := Nat.mul_le_mul hk1 hk1
    nlinarith
  have h4le : 4*k ≤ 4*k^3 := by
    calc
      4 * k = (4 * k) * 1 := by ring
      _ ≤ (4 * k) * k^2 := Nat.mul_le_mul_left (4*k) hsq
      _ = 4 * k^3 := by ring
  have h34 : 3*k ≤ 4*k := Nat.mul_le_mul_right k (by norm_num : 3 ≤ 4)
  exact (h34.trans h4le).trans hq4

/-- In the large-`q` range, the Sophie Germain pair comparison with the best
index-`k` family-A value is exactly the sufficiency cutoff. -/
theorem sg_pair_gt_familyA_iff_le_of_large_index {q k ℓ : ℕ}
    (hq : q.Prime) (hk2 : 2 ≤ k) (hq4 : 4 * k ^ 3 ≤ q)
    (hp : (2 * k * q + 1).Prime)
    (hℓ : ℓ.Prime) (hpℓ : (2 * ℓ + 1).Prime) :
    qConfigValue q (2 * k * q + 1) < sgConfigValue ℓ (2 * ℓ + 1) ↔
      ℓ ≤ k*q - 2*(k^2-1) := by
  constructor
  · intro hlt
    by_contra hnot
    have hcutlt : k*q - 2*(k^2-1) < ℓ := Nat.lt_of_not_ge hnot
    have hsucc : (k*q - 2*(k^2-1)) + 1 ≤ ℓ := Nat.succ_le_of_lt hcutlt
    have hinputeq : k*q - 2*k^2 + 3 = (k*q - 2*(k^2-1)) + 1 := by
      rw [transition_nec_endpoint_input_eq k q hk2 hq4,
        transition_nec_endpoint_succ_eq k q hk2 hq4]
    have hge : k*q - 2*k^2 + 3 ≤ ℓ := by
      simpa [hinputeq] using hsucc
    have hloss := sg_pair_lt_familyA_of_ge hq hk2 hq4 hp hℓ hpℓ hge
    exact (not_lt_of_gt hloss) hlt
  · intro hle
    exact sg_pair_gt_familyA_of_le hq hk2
      (three_mul_le_of_index_large hk2 hq4) hp hℓ hpℓ hle

/-- The all-index transition rule under the strict Sophie Germain condition:
some family-B Sophie Germain pair attains the maximum exactly when there is a
Sophie Germain prime above `q` at or below the uniform cutoff. -/
theorem familyB_wins_iff_all_index {q k : ℕ} {c : ℚ}
    (hq : q.Prime) (hk2 : 2 ≤ k) (hq4 : 4 * k ^ 3 ≤ q)
    (hindex : primeIndex q = k) (hstrict : SGConditionStrict q)
    (hc : IsConfigMax q c) :
    (∃ ℓ : ℕ, IsSGPrimeAbove q ℓ ∧ c = sgConfigValue ℓ (2 * ℓ + 1)) ↔
      ∃ ℓ : ℕ, IsSGPrimeAbove q ℓ ∧ ℓ ≤ k*q - 2*(k^2-1) := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hq3k : 3*k ≤ q := three_mul_le_of_index_large hk2 hq4
  have hqodd : q ≠ 2 := by omega
  have hp0 := primeIndex_prime hq0
  rw [hindex] at hp0
  have hcomm : 2*q*k + 1 = 2*k*q + 1 := by ring
  rw [hcomm] at hp0
  have hfam : familyAPrime q = 2*k*q + 1 := by
    unfold familyAPrime
    rw [hindex]
    ring
  constructor
  · intro hwin
    obtain ⟨ℓ, hsg, hceq⟩ := hwin
    obtain ⟨hℓ, hpℓ, hqℓ⟩ := hsg
    have hAconf : IsGeneralQConfigurationValue q
        (qConfigValue q (familyAPrime q)) :=
      Or.inl ⟨familyAPrime q, familyAPrime_prime hq0,
        familyAPrime_dvd_pred hq0, rfl⟩
    have hAle : qConfigValue q (2*k*q+1) ≤ sgConfigValue ℓ (2*ℓ+1) := by
      have h := hc.2 _ hAconf
      rw [hfam, hceq] at h
      exact h
    have hle : ℓ ≤ k*q - 2*(k^2-1) := by
      by_contra hnot
      have hcutlt : k*q - 2*(k^2-1) < ℓ := Nat.lt_of_not_ge hnot
      have hsucc : (k*q - 2*(k^2-1)) + 1 ≤ ℓ := Nat.succ_le_of_lt hcutlt
      have hinputeq : k*q - 2*k^2 + 3 = (k*q - 2*(k^2-1)) + 1 := by
        rw [transition_nec_endpoint_input_eq k q hk2 hq4,
          transition_nec_endpoint_succ_eq k q hk2 hq4]
      have hge : k*q - 2*k^2 + 3 ≤ ℓ := by
        simpa [hinputeq] using hsucc
      have hloss := sg_pair_lt_familyA_of_ge hq hk2 hq4 hp0 hℓ hpℓ hge
      exact (not_lt_of_ge hAle) hloss
    exact ⟨ℓ, ⟨hℓ, hpℓ, hqℓ⟩, hle⟩
  · intro hex
    obtain ⟨ℓ, hsg, hlecut⟩ := hex
    obtain ⟨hℓ, hpℓ, hqℓ⟩ := hsg
    have hwin := sg_pair_gt_familyA_of_le hq hk2 hq3k hp0 hℓ hpℓ hlecut
    have hwinA : qConfigValue q (familyAPrime q) < sgConfigValue ℓ (2*ℓ+1) := by
      rw [hfam]
      exact hwin
    have hdvd : ℓ ∣ 2 * ℓ + 1 - 1 := by
      use 2
      omega
    have hSconf : IsGeneralQConfigurationValue q (sgConfigValue ℓ (2*ℓ+1)) :=
      Or.inr ⟨ℓ, 2*ℓ+1, hℓ, hqℓ, hpℓ, hdvd, rfl⟩
    have hSlemax : sgConfigValue ℓ (2*ℓ+1) ≤ c := hc.2 _ hSconf
    have htwo := configMax_eq_two_candidates hq hqodd hstrict hc
    rcases htwo with hcA | hcB
    · rw [hcA] at hSlemax
      exact False.elim ((not_lt_of_ge hSlemax) hwinA)
    · obtain ⟨ℓ0, hsg0, hmin0, hcmax⟩ := hcB
      obtain ⟨hℓ0, hpℓ0, hqℓ0⟩ := hsg0
      have hℓ0le : ℓ0 ≤ ℓ := hmin0 ℓ ⟨hℓ, hpℓ, hqℓ⟩
      have hℓ0cut : ℓ0 ≤ k*q - 2*(k^2-1) := hℓ0le.trans hlecut
      have hwin0 := sg_pair_gt_familyA_of_le hq hk2 hq3k hp0 hℓ0 hpℓ0 hℓ0cut
      have hwin0A : qConfigValue q (familyAPrime q) <
          sgConfigValue ℓ0 (2*ℓ0+1) := by
        rw [hfam]
        exact hwin0
      have hmaxeq : max (qConfigValue q (familyAPrime q))
          (sgConfigValue ℓ0 (2 * ℓ0 + 1)) =
          sgConfigValue ℓ0 (2 * ℓ0 + 1) := max_eq_right hwin0A.le
      have hcS : c = sgConfigValue ℓ0 (2 * ℓ0 + 1) := by
        rw [hmaxeq] at hcmax
        exact hcmax
      exact ⟨ℓ0, ⟨hℓ0, hpℓ0, hqℓ0⟩, hcS⟩


/-- At index two the uniform cutoff is `2q - 6`; for odd `ℓ` this is the same
integral inequality as the sharper odd-prime form `ℓ ≤ 2q - 7` used in the
index-two theorem. -/
lemma index_two_cutoff_odd_iff {q ℓ : ℕ} (hq : 4 ≤ q) (hodd : Odd ℓ) :
    ℓ ≤ 2*q - 2*(2^2-1) ↔ ℓ ≤ 2*q - 7 := by
  obtain ⟨r, hr⟩ := hodd
  omega

end PsiQ2
