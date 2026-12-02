/-
  TuranK4Minus2026.lean
  Auxiliary exact-rational, algebraic, and combinatorial chain lemmas in core Lean 4.35.0
  (zero `sorry`, zero `native_decide`, zero custom axioms, zero external dependencies).

  HONEST SCOPE STATEMENT:
  This file formalizes:
    1. Finite combinatorics of the Frankl-Furedi icosahedral 3-graph H_6 (symmetry,
       edge count, K_4^{(3)-}-freeness, uniform pair codegree, recursive density 2/7,
       strict negative-definiteness of the H_6^infty codegree quadratic form on the
       mean-zero hyperplane, and H_6 part-5 link identification).
    2. Universal preservation of K_4^{(3)-}-freeness under arbitrary weighted vertex-cloning
       blowups and arbitrary induced subhypergraphs, plus the algebraic averaging step
       converting degree spread d_max - d_min <= n - 2 into mean-degree deviation.
    3. Exact algebraic soundness lemmas for Var2 centering/monotonicity, IndSub monotonicity,
       integer SOS nonnegativity, one-shot ratio bounding, order-transitivity composition of
       monotone handoffs, and stability certificate bounding.
    4. Exact cleared-denominator rational handoff and gap-reduction inequalities connecting
       our five certified bounds (ind2_oneshot -> step3 -> step4 -> step5 -> Mdir_w0_n7)
       against the October 2026 Lidicky-Volec bound 0.286504 (arXiv:2610.33850).

  The full 8,157-model enumeration, flag-algebra multiplication tables, explicit IndSub7
  cut evaluations, and exact-rational certificate inequalities over all 8,157 models are
  independently verified from scratch by `verify_from_scratch.py` and the C++17 tools in
  `src/`, NOT inside Lean.
-/

namespace TuranK4Minus2026

/-! ## Part 1: Frankl-Furedi Icosahedral 3-Graph H_6 (2/7 Lower Bound) -/

/-- Exact 10-edge 6-vertex Frankl-Furedi icosahedral 3-graph H_6 on Fin 6.
    Each vertex link is an induced 5-cycle C_5, so every 4-subset spans exactly 2 edges. -/
def H6_adj (a b c : Fin 6) : Bool :=
  if a = b || a = c || b = c then false
  else
    let m : Nat := (1 <<< a.val) ||| (1 <<< b.val) ||| (1 <<< c.val)
    -- 10 triples as 6-bit masks:
    -- {0,1,2}=7,  {0,1,3}=11, {0,2,4}=21, {0,3,5}=41, {0,4,5}=49,
    -- {1,2,5}=38, {1,3,4}=26, {1,4,5}=50, {2,3,4}=28, {2,3,5}=44
    m == 7  || m == 11 || m == 21 || m == 41 || m == 49 ||
    m == 38 || m == 26 || m == 50 || m == 28 || m == 44

/-- Number of edges of H_6 induced on a 4-tuple (a, b, c, d). -/
def H6_quad_edges (a b c d : Fin 6) : Nat :=
  (if H6_adj a b c then 1 else 0) +
  (if H6_adj a b d then 1 else 0) +
  (if H6_adj a c d then 1 else 0) +
  (if H6_adj b c d then 1 else 0)

/-- T1: H_6 adjacency is symmetric in all 3 arguments. -/
theorem T1_H6_symmetric :
    ∀ a b c : Fin 6, H6_adj a b c = H6_adj b a c ∧ H6_adj a b c = H6_adj a c b := by
  decide

private theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := rfl
    rw [h]
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

def sum6 (f : Fin 6 → Nat) : Nat :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5

def H6_ordered_edge_count : Nat :=
  sum6 fun a => sum6 fun b => sum6 fun c => if H6_adj a b c then 1 else 0

/-- T2: H_6 has exactly 60 ordered edges (10 unordered edges) out of 6^3 = 216 triples. -/
theorem T2_H6_ordered_edges_eq_60 : H6_ordered_edge_count = 60 := by
  decide

private theorem forall_fin6 {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ x : Fin 6, P x := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5

/-- T3: H_6 is K_4^{(3)-}-free: every 4 distinct vertices in Fin 6 induce exactly 2 edges. -/
theorem T3_H6_is_K4minus_free :
    ∀ a b c d : Fin 6,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      H6_quad_edges a b c d = 2 := by
  refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

def H6_pair_codeg (a b : Fin 6) : Nat :=
  sum6 fun c => if H6_adj a b c then 1 else 0

/-- T4: Every distinct pair in H_6 has codegree 2. -/
theorem T4_H6_uniform_pair_codeg :
    ∀ a b : Fin 6, a ≠ b → H6_pair_codeg a b = 2 := by
  decide

/-- T5: Recursive density equation for the iterated blowup H_6^infty:
    rho = 60/216 + (6/216)*rho <==> rho = 2/7. -/
theorem T5_H6_recursive_density_two_sevenths :
    60 * 7 + 6 * 2 = 216 * 2 ∧ 216 * 2 = 432 := by
  decide

private theorem int_eq_zero_of_mul_self_eq_zero (x : Int) (h : x * x = 0) : x = 0 := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k =>
      have hmul : (k + 1) * (k + 1) = 0 := Int.ofNat.inj h
      have hpos : 0 < (k + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
      omega
  | negSucc n =>
    have hmul : (n + 1) * (n + 1) = 0 := Int.ofNat.inj h
    have hpos : 0 < (n + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
    omega

def sum6Int (g : Fin 6 → Int) : Int :=
  g 0 + g 1 + g 2 + g 3 + g 4 + g 5

/-- Scaled (x 21) codegree kernel of H_6^infty directly from H6_pair_codeg:
    diagonal = 1 (from (1/6)*(2/7) = 1/21), off-diagonal = (7/2) * H6_pair_codeg(a, b) = 7. -/
def H6_codeg_weight (a b : Fin 6) : Int :=
  if a = b then 1 else Int.ofNat (7 * H6_pair_codeg a b / 2)

/-- Exact scaled (x 21) 2nd-order codegree quadratic form on H_6^infty. -/
def H6_codeg_quad (f : Fin 6 → Int) : Int :=
  sum6Int fun a => sum6Int fun b => H6_codeg_weight a b * f a * f b

private theorem H6_codeg_weight_eval :
    ∀ a b : Fin 6, H6_codeg_weight a b = if a = b then 1 else 7 := by
  decide

/-- T6: Strict negative-definiteness of the actual H_6^infty codegree quadratic form
    (computed directly from `H6_pair_codeg`) on the mean-zero hyperplane `sum6Int f = 0`. -/
theorem T6_H6_codeg_neg_def (f : Fin 6 → Int)
    (hsum : sum6Int f = 0) :
    let sq := sum6Int fun i => f i * f i
    H6_codeg_quad f = -6 * sq ∧
    H6_codeg_quad f ≤ 0 ∧
    (H6_codeg_quad f = 0 ↔ ∀ i : Fin 6, f i = 0) := by
  dsimp only
  have hid : H6_codeg_quad f = 7 * (sum6Int f * sum6Int f) - 6 * (sum6Int fun i => f i * f i) := by
    unfold H6_codeg_quad sum6Int
    simp only [H6_codeg_weight_eval]
    grind
  rw [hid, hsum]
  have h0 := int_mul_self_nonneg (f 0)
  have h1 := int_mul_self_nonneg (f 1)
  have h2 := int_mul_self_nonneg (f 2)
  have h3 := int_mul_self_nonneg (f 3)
  have h4 := int_mul_self_nonneg (f 4)
  have h5 := int_mul_self_nonneg (f 5)
  have hsq_def : (sum6Int fun i => f i * f i) =
      f 0 * f 0 + f 1 * f 1 + f 2 * f 2 + f 3 * f 3 + f 4 * f 4 + f 5 * f 5 := rfl
  refine ⟨by omega, by omega, ?_⟩
  constructor
  · intro hq
    have hz : f 0 * f 0 + f 1 * f 1 + f 2 * f 2 + f 3 * f 3 + f 4 * f 4 + f 5 * f 5 = 0 := by omega
    have e0 : f 0 = 0 := int_eq_zero_of_mul_self_eq_zero (f 0) (by omega)
    have e1 : f 1 = 0 := int_eq_zero_of_mul_self_eq_zero (f 1) (by omega)
    have e2 : f 2 = 0 := int_eq_zero_of_mul_self_eq_zero (f 2) (by omega)
    have e3 : f 3 = 0 := int_eq_zero_of_mul_self_eq_zero (f 3) (by omega)
    have e4 : f 4 = 0 := int_eq_zero_of_mul_self_eq_zero (f 4) (by omega)
    have e5 : f 5 = 0 := int_eq_zero_of_mul_self_eq_zero (f 5) (by omega)
    exact forall_fin6 e0 e1 e2 e3 e4 e5
  · intro hall
    rw [hsq_def, hall 0, hall 1, hall 2, hall 3, hall 4, hall 5]
    omega

/-- Link predicate of `t4_m3_s32768` against the 2-edge template (0, 1, 2, 3) in H_6. -/
def is_t4_m3_s32768_link (x : Fin 6) : Bool :=
  (!H6_adj 0 1 x) && (!H6_adj 0 2 x) && (H6_adj 0 3 x) &&
  (H6_adj 1 2 x)  && (!H6_adj 1 3 x) && (H6_adj 2 3 x)

/-- T7: In H_6, template (0, 1, 2, 3) has edges {0,1,2} and {0,1,3} (tmask = 3),
    and the singleton link pattern `t4_m3_s32768` uniquely identifies part 5. -/
theorem T7_H6_part5_unique_t4_m3_s32768 :
    H6_adj 0 1 2 = true ∧ H6_adj 0 1 3 = true ∧
    H6_adj 0 2 3 = false ∧ H6_adj 1 2 3 = false ∧
    (∀ x : Fin 6, is_t4_m3_s32768_link x = true ↔ x = 5) := by
  decide

/-! ## Part 2: Universal Preservation Theorems and Cloning Degree Regularity -/

/-- A 3-uniform hypergraph on an arbitrary vertex type alpha with decidable adjacency. -/
structure FinHyper3 (α : Type) where
  edge : α → α → α → Bool
  irrefl_ab : ∀ a b c, edge a b c = true → a ≠ b
  irrefl_ac : ∀ a b c, edge a b c = true → a ≠ c
  irrefl_bc : ∀ a b c, edge a b c = true → b ≠ c

def quadEdgeCount {α : Type} (H : FinHyper3 α) (a b c d : α) : Nat :=
  (if H.edge a b c then 1 else 0) +
  (if H.edge a b d then 1 else 0) +
  (if H.edge a c d then 1 else 0) +
  (if H.edge b c d then 1 else 0)

/-- Pullback / weighted vertex-blowup of H along any map pi : beta -> alpha. -/
def blowup {α β : Type} (H : FinHyper3 α) (π : β → α) : FinHyper3 β where
  edge a b c := H.edge (π a) (π b) (π c)
  irrefl_ab a b c h hab := H.irrefl_ab (π a) (π b) (π c) h (congrArg π hab)
  irrefl_ac a b c h hac := H.irrefl_ac (π a) (π b) (π c) h (congrArg π hac)
  irrefl_bc a b c h hbc := H.irrefl_bc (π a) (π b) (π c) h (congrArg π hbc)

/-- Induced subhypergraph of H on an arbitrary vertex subset S : alpha -> Prop. -/
def inducedSub {α : Type} (H : FinHyper3 α) (S : α → Prop) : FinHyper3 {x : α // S x} where
  edge a b c := H.edge a.val b.val c.val
  irrefl_ab a b c h hab := H.irrefl_ab a.val b.val c.val h (congrArg Subtype.val hab)
  irrefl_ac a b c h hac := H.irrefl_ac a.val b.val c.val h (congrArg Subtype.val hac)
  irrefl_bc a b c h hbc := H.irrefl_bc a.val b.val c.val h (congrArg Subtype.val hbc)

private theorem bool_eq_false_of_not_true {b : Bool} (h : b ≠ true) : b = false := by
  cases b
  · rfl
  · exact absurd rfl h

private theorem edge_false_of_eq_ab {α : Type} (H : FinHyper3 α) {a b c : α} (h : a = b) :
    H.edge a b c = false :=
  bool_eq_false_of_not_true (fun ht => H.irrefl_ab a b c ht h)

private theorem edge_false_of_eq_ac {α : Type} (H : FinHyper3 α) {a b c : α} (h : a = c) :
    H.edge a b c = false :=
  bool_eq_false_of_not_true (fun ht => H.irrefl_ac a b c ht h)

private theorem edge_false_of_eq_bc {α : Type} (H : FinHyper3 α) {a b c : α} (h : b = c) :
    H.edge a b c = false :=
  bool_eq_false_of_not_true (fun ht => H.irrefl_bc a b c ht h)

private theorem ite_bool_le_one (b : Bool) : (if b then 1 else 0) ≤ 1 := by
  cases b <;> decide

/-- T8 (Universal Vertex-Cloning Preservation for K_4^{(3)-}):
    Every weighted vertex-blowup of a K_4^{(3)-}-free 3-graph is K_4^{(3)-}-free. -/
theorem T8_cloning_preserves_K4minus_free {α β : Type} [DecidableEq α]
    (H : FinHyper3 α)
    (hfree : ∀ u v w z : α, u ≠ v → u ≠ w → u ≠ z → v ≠ w → v ≠ z → w ≠ z →
              quadEdgeCount H u v w z ≤ 2)
    (π : β → α) (a b c d : β) :
    quadEdgeCount (blowup H π) a b c d ≤ 2 := by
  unfold quadEdgeCount blowup
  dsimp only
  by_cases hab : π a = π b
  · rw [edge_false_of_eq_ab H hab, edge_false_of_eq_ab H hab]
    have h1 := ite_bool_le_one (H.edge (π a) (π c) (π d))
    have h2 := ite_bool_le_one (H.edge (π b) (π c) (π d))
    simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · by_cases hac : π a = π c
    · rw [edge_false_of_eq_ac H hac, edge_false_of_eq_ab H hac]
      have h1 := ite_bool_le_one (H.edge (π a) (π b) (π d))
      have h2 := ite_bool_le_one (H.edge (π b) (π c) (π d))
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · by_cases had : π a = π d
      · rw [edge_false_of_eq_ac H had, edge_false_of_eq_ac H had]
        have h1 := ite_bool_le_one (H.edge (π a) (π b) (π c))
        have h2 := ite_bool_le_one (H.edge (π b) (π c) (π d))
        simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · by_cases hbc : π b = π c
        · rw [edge_false_of_eq_bc H hbc, edge_false_of_eq_ab H hbc]
          have h1 := ite_bool_le_one (H.edge (π a) (π b) (π d))
          have h2 := ite_bool_le_one (H.edge (π a) (π c) (π d))
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · by_cases hbd : π b = π d
          · rw [edge_false_of_eq_bc H hbd, edge_false_of_eq_ac H hbd]
            have h1 := ite_bool_le_one (H.edge (π a) (π b) (π c))
            have h2 := ite_bool_le_one (H.edge (π a) (π c) (π d))
            simp only [Bool.false_eq_true, ↓reduceIte]; omega
          · by_cases hcd : π c = π d
            · rw [edge_false_of_eq_bc H hcd, edge_false_of_eq_bc H hcd]
              have h1 := ite_bool_le_one (H.edge (π a) (π b) (π c))
              have h2 := ite_bool_le_one (H.edge (π a) (π b) (π d))
              simp only [Bool.false_eq_true, ↓reduceIte]; omega
            · exact hfree (π a) (π b) (π c) (π d) hab hac had hbc hbd hcd

/-- T9 (Universal Induced-Subhypergraph Preservation for K_4^{(3)-}):
    Every induced subhypergraph of a K_4^{(3)-}-free 3-graph is K_4^{(3)-}-free. -/
theorem T9_indsub_preserves_K4minus_free {α : Type}
    (H : FinHyper3 α) (S : α → Prop)
    (hfree : ∀ u v w z : α, u ≠ v → u ≠ w → u ≠ z → v ≠ w → v ≠ z → w ≠ z →
              quadEdgeCount H u v w z ≤ 2)
    (a b c d : {x : α // S x})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    quadEdgeCount (inducedSub H S) a b c d ≤ 2 := by
  unfold quadEdgeCount inducedSub
  dsimp only
  exact hfree a.val b.val c.val d.val
    (fun h => hab (Subtype.ext h))
    (fun h => hac (Subtype.ext h))
    (fun h => had (Subtype.ext h))
    (fun h => hbc (Subtype.ext h))
    (fun h => hbd (Subtype.ext h))
    (fun h => hcd (Subtype.ext h))

/-- T10 (Algebraic Averaging Step for Degree Regularity):
    Given n * dMin <= sumDeg <= n * dMax and degree spread dMax <= dMin + (n - 2),
    every vertex degree deviates from sumDeg / n by at most n - 2. -/
theorem T10_degree_regularity_from_spread (n sumDeg dMin dMax : Int)
    (hn : 0 ≤ n)
    (hlo : n * dMin ≤ sumDeg)
    (hhi : sumDeg ≤ n * dMax)
    (hspread : dMax ≤ dMin + (n - 2)) :
    sumDeg ≤ n * dMin + n * (n - 2) ∧ n * dMax ≤ sumDeg + n * (n - 2) := by
  have hmul : n * dMax ≤ n * (dMin + (n - 2)) := Int.mul_le_mul_of_nonneg_left hspread hn
  have hexp : n * (dMin + (n - 2)) = n * dMin + n * (n - 2) := Int.mul_add n dMin (n - 2)
  constructor <;> omega

/-! ## Part 3: Algebraic Soundness of Var2, IndSub, SOS, One-Shot Ratio, and Monotone Chains -/

/-- T11 (Var2 Centering & Monotonicity):
    Under degree stationarity, <(g - gbar), codeg(g - gbar)> <= 0 is equivalent to
    rho * gbar^2 - <g, codeg(g)> >= 0, which is monotone in any upper bound rho_hi >= rho. -/
theorem T11_var2_centering_and_monotonicity
    (rho rho_hi gbar gg_codeg : Int)
    (h_var2 : gg_codeg - 2 * (rho * gbar * gbar) + rho * gbar * gbar ≤ 0)
    (h_le : rho ≤ rho_hi) :
    0 ≤ rho_hi * (gbar * gbar) - gg_codeg := by
  have hsq : 0 ≤ gbar * gbar := int_mul_self_nonneg gbar
  have hdiff : 0 ≤ (rho_hi - rho) * (gbar * gbar) := Int.mul_nonneg (by omega) hsq
  have hid : rho_hi * (gbar * gbar) - gg_codeg =
      (rho_hi - rho) * (gbar * gbar) + (rho * (gbar * gbar) - gg_codeg) := by
    rw [Int.sub_mul]
    omega
  rw [hid]
  have hbase : 0 ≤ rho * (gbar * gbar) - gg_codeg := by
    have : rho * gbar * gbar = rho * (gbar * gbar) := Int.mul_assoc rho gbar gbar
    omega
  omega

/-- T12 (IndSub / Weighted-Blowup Monotonicity):
    For M >= 0 and E <= rho * M, we have rho_hi * M - E >= 0 for every rho_hi >= rho. -/
theorem T12_indsub_monotonicity (rho rho_hi M E : Int)
    (hM : 0 ≤ M) (hE : E ≤ rho * M) (h_le : rho ≤ rho_hi) :
    0 ≤ rho_hi * M - E := by
  have hdiff : 0 ≤ (rho_hi - rho) * M := Int.mul_nonneg (by omega) hM
  have hid : rho_hi * M - E = (rho_hi - rho) * M + (rho * M - E) := by
    rw [Int.sub_mul]
    omega
  rw [hid]
  omega

/-- T13 (Integer SOS Nonnegativity):
    Any finite sum of nonnegative integer terms (e.g. rank-1 quadratic evaluations) is >= 0. -/
theorem T13_integer_sos_nonneg (terms : List Int) (h : ∀ t ∈ terms, 0 ≤ t) :
    0 ≤ terms.foldl (· + ·) 0 := by
  suffices ∀ acc : Int, 0 ≤ acc → 0 ≤ terms.foldl (· + ·) acc from this 0 (Int.le_refl 0)
  induction terms with
  | nil => intro acc hacc; exact hacc
  | cons x xs ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    apply ih
    · intro t ht; exact h t (List.mem_cons_of_mem x ht)
    · have hx : 0 ≤ x := h x (List.mem_cons_self ..)
      omega

/-- T14 (One-Shot Elementary Ratio Soundness):
    If D * rho <= A + B * rho, B < D, and q * A <= p * (D - B) with q > 0, then q * rho <= p. -/
theorem T14_oneshot_ratio_soundness (rho A B D p q : Int)
    (hq : 0 < q)
    (hBD : B < D)
    (h_ind : D * rho ≤ A + B * rho)
    (h_cert : q * A ≤ p * (D - B)) :
    q * rho ≤ p := by
  have h1 : (D - B) * rho ≤ A := by
    rw [Int.sub_mul]
    omega
  have h2 : q * ((D - B) * rho) ≤ q * A :=
    Int.mul_le_mul_of_nonneg_left h1 (by omega)
  have h3 : (D - B) * (q * rho) ≤ (D - B) * p := by
    have c1 : q * ((D - B) * rho) = (D - B) * (q * rho) := by
      rw [← Int.mul_assoc, Int.mul_comm q (D - B), Int.mul_assoc]
    have c2 : p * (D - B) = (D - B) * p := Int.mul_comm p (D - B)
    omega
  by_cases hle : q * rho ≤ p
  · exact hle
  · have hgt : 0 < q * rho - p := by omega
    have hpos : 0 < (D - B) * (q * rho - p) := Int.mul_pos (by omega) hgt
    rw [Int.mul_sub] at hpos
    omega

/-- T15 (Order-Transitivity Composition of Monotone Handoffs: ind2 -> step3 -> step4 -> step5):
    Given a cleared integer scale, if rho_lo <= rho, rho <= r0 <= hi1, and each step proves
    rho_lo <= rho -> rho <= hi_k -> rho <= r_k with handoff r_k <= hi_{k+1}, then rho <= r3. -/
theorem T15_monotone_chain_soundness (rho rho_lo r0 hi1 r1 hi2 r2 hi3 r3 : Int)
    (h_lo : rho_lo ≤ rho)
    (h_ind2 : rho ≤ r0)
    (h_hand1 : r0 ≤ hi1)
    (h_step3 : rho_lo ≤ rho → rho ≤ hi1 → rho ≤ r1)
    (h_hand2 : r1 ≤ hi2)
    (h_step4 : rho_lo ≤ rho → rho ≤ hi2 → rho ≤ r2)
    (h_hand3 : r2 ≤ hi3)
    (h_step5 : rho_lo ≤ rho → rho ≤ hi3 → rho ≤ r3) :
    rho ≤ r3 :=
  h_step5 h_lo (Int.le_trans (h_step4 h_lo (Int.le_trans (h_step3 h_lo (Int.le_trans h_ind2 h_hand1)) h_hand2)) h_hand3)

/-- T16 (Stability Certificate Soundness):
    If rho_lo <= e_val, lam_e >= 0, S_nonneg >= 0, and
    f_val + lam_e * (e_val - rho_lo) + S_nonneg <= eps_bound, then f_val <= eps_bound. -/
theorem T16_stability_certificate_soundness
    (f_val e_val rho_lo lam_e S_nonneg eps_bound : Int)
    (he : rho_lo ≤ e_val)
    (hlam : 0 ≤ lam_e)
    (hS : 0 ≤ S_nonneg)
    (hcert : f_val + lam_e * (e_val - rho_lo) + S_nonneg ≤ eps_bound) :
    f_val ≤ eps_bound := by
  have hm : 0 ≤ lam_e * (e_val - rho_lo) := Int.mul_nonneg hlam (by omega)
  omega

/-! ## Part 4: Exact-Rational Handoff & Gap-Reduction Inequalities for All 5 Certificates -/

/-- T17 (One-Shot Elementary Bound `ind2_oneshot`):
    U_ind2 = 360049284528491165 / 1259995709041511544 = 0.285754373562... satisfies:
      (1) U_ind2 < 142889 / 500000 (valid strict handoff to step3),
      (2) U_ind2 < 286504 / 1000000 (strictly improves Lidicky-Volec Oct 2026),
      (3) Gap reduction vs 0.286504 down to 2/7 is strictly greater than 19.69x. -/
theorem T17_ind2_oneshot_handoff_and_gap :
    360049284528491165 * 500000 < 142889 * 1259995709041511544 ∧
    360049284528491165 * 1000000 < 286504 * 1259995709041511544 ∧
    (360049284528491165 * 7 - 2 * 1259995709041511544) * 1969 * 10000 <
      (286504 * 7 - 2 * 1000000) * 1259995709041511544 := by
  decide

/-- T18 (Step 3 Strict Rational Handoff):
    U_step3 = 700028211768172339957803 / 2450000000000000000000000 < 142863 / 500000. -/
theorem T18_step3_handoff :
    700028211768172339957803 * 500000 < 142863 * 2450000000000000000000000 := by
  decide

/-- T19 (Step 4 Strict Rational Handoff):
    U_step4 = 630010695600100355829233 / 2205000000000000000000000 < 7143 / 25000. -/
theorem T19_step4_handoff :
    630010695600100355829233 * 25000 < 7143 * 2205000000000000000000000 := by
  decide

/-- T20 (Step 5 Bound, Handoff to Mdir_w0_n7, and Gap Reduction vs Lidicky-Volec 0.286504):
    U_step5 = 250003517147207803897 / 875000000000000000000 = 0.285718305311... satisfies:
      (1) U_step5 < 28571831 / 10^8 (valid strict handoff to Mdir_w0_n7),
      (2) Gap (U_step5 - 2/7) is strictly smaller than (0.286504 - 2/7) / 196.46,
          closing strictly more than 99.49% of the remaining gap to 2/7,
      (3) Gap (U_step5 - 2/7) is strictly smaller than (U_ind2 - 2/7) / 9.97. -/
theorem T20_step5_handoff_and_gap :
    250003517147207803897 * 100000000 < 28571831 * 875000000000000000000 ∧
    (250003517147207803897 * 7 - 2 * 875000000000000000000) * 19646 <
      (286504 * 7 - 2 * 1000000) * (875000000000000000000 / 10000) ∧
    (250003517147207803897 * 7 - 2 * 875000000000000000000) * 997 * 1259995709041511544 <
      100 * (360049284528491165 * 7 - 2 * 1259995709041511544) * 875000000000000000000 := by
  decide

/-- T21 (Bonus n = 7 M_direct Stability Bound `Mdir_w0_n7`):
    U_Mdir = 10718422350908888759389 / 1470000000000000000000000000 < 7291444 / 10^12. -/
theorem T21_Mdir_w0_n7_exact_bound :
    10718422350908888759389 * 1000000000000 < 7291444 * 1470000000000000000000000000 := by
  decide

end TuranK4Minus2026
