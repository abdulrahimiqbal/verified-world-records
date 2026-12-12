import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

/-!
# Core Hypergraph Infrastructure for Erdős #757 (`7/13`, `13τ ≤ 3n + 3m + c`)

Definitions and structural lemmas for linear, 3-uniform, `F₇`-free hypergraphs with no
nonempty 3-regular subhypergraph (class `𝒦`, `InK`), with potential
`φ(E) = 3n + 3m + c − 13τ`.

The base hypergraph definitions (`verts`, `IsL3`, `IsTransversal`, `deg`, `del`, `F7Free`, `tau`,
`adjGraph`, `ncomp`, `comps`, `IsClosedIn`) and pure structural lemmas follow
open-problems-lab / A. Ouahchi's `Erdos757` formalization (Apache-2.0).
-/

namespace E757SevenThirteenths

variable {α : Type*} [DecidableEq α]
/-- The vertex set: the union of the edges (vertices in no edge are ignored). -/
def verts (E : Finset (Finset α)) : Finset α := E.biUnion id

/-- 3-uniform and linear: every edge has 3 vertices, and two edges share at most one. -/
structure IsL3 (E : Finset (Finset α)) : Prop where
  card3 : ∀ e ∈ E, e.card = 3
  linear : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1

/-- `T` meets every edge. -/
def IsTransversal (E : Finset (Finset α)) (T : Finset α) : Prop :=
  ∀ e ∈ E, (e ∩ T).Nonempty

/-- Degree of a vertex: the number of edges containing it. -/
def deg (E : Finset (Finset α)) (x : α) : ℕ := (E.filter (x ∈ ·)).card

/-- `H - X`: delete the vertices in `X` and every edge meeting `X`. -/
def del (E : Finset (Finset α)) (X : Finset α) : Finset (Finset α) :=
  E.filter (fun e => Disjoint e X)

/-- No copy of `F₇` (edges 012, 034, 056, 135, 246 on seven distinct vertices). -/
def F7Free (E : Finset (Finset α)) : Prop :=
  ∀ g : Fin 7 → α, Function.Injective g →
    ¬ (({g 0, g 1, g 2} : Finset α) ∈ E ∧ ({g 0, g 3, g 4} : Finset α) ∈ E ∧
      ({g 0, g 5, g 6} : Finset α) ∈ E ∧ ({g 1, g 3, g 5} : Finset α) ∈ E ∧
      ({g 2, g 4, g 6} : Finset α) ∈ E)

/-- The transversal number `τ`. -/
noncomputable def tau (E : Finset (Finset α)) : ℕ :=
  sInf {k | ∃ T : Finset α, IsTransversal E T ∧ T.card = k}

/-- A `τ`-set: a transversal with exactly `τ` elements. -/
def IsTauSet (E : Finset (Finset α)) (T : Finset α) : Prop :=
  IsTransversal E T ∧ T.card = tau E

/-- Two different vertices are adjacent when some edge contains both. -/
def adjGraph (E : Finset (Finset α)) : SimpleGraph α :=
  SimpleGraph.fromRel (fun x y => ∃ e ∈ E, x ∈ e ∧ y ∈ e)

/-- `c`: the number of components. Only vertices in some edge count. -/
noncomputable def ncomp (E : Finset (Finset α)) : ℕ :=
  ((adjGraph E).connectedComponentMk '' (↑(verts E) : Set α)).ncard


/-- No nonempty 3-regular subhypergraph. -/
def No3Reg (E : Finset (Finset α)) : Prop :=
  ∀ Q ⊆ E, Q.Nonempty → ∃ v ∈ verts Q, deg Q v ≠ 3

/-- The class `𝒦`: linear, 3-uniform, `F₇`-free, and with no nonempty 3-regular subhypergraph. -/
def InK (E : Finset (Finset α)) : Prop := IsL3 E ∧ F7Free E ∧ No3Reg E

/-- `φ = 3n + 3m + c − 13τ`. Our main theorem proves `0 ≤ φ` on `𝒦`. -/
noncomputable def phi (E : Finset (Finset α)) : ℤ :=
  3 * ((verts E).card : ℤ) + 3 * (E.card : ℤ) + (ncomp E : ℤ) - 13 * (tau E : ℤ)

/-- `E` has a leaf (a vertex of degree 1). -/
def HasLeaf (E : Finset (Finset α)) : Prop :=
  ∃ z ∈ verts E, deg E z = 1

/-- Leafy exceptional graphs `ℰ_leaf`: either a single edge (`m = 1`), or a `(10, 7, 1, 4)`
hypergraph with a unique leaf. -/
def IsLeafyEx (E : Finset (Finset α)) : Prop :=
  E.card = 1 ∨
    (E.card = 7 ∧ (verts E).card = 10 ∧ tau E = 4 ∧
      ∃ z ∈ verts E, deg E z = 1 ∧ ∀ w ∈ verts E, deg E w = 1 → w = z)

/-- The strengthened inductive property: `φ(E) ≥ 0`, and if `E` is connected with a leaf and
not in `ℰ_leaf`, then `φ(E) ≥ 1`. -/
def Good (E : Finset (Finset α)) : Prop :=
  0 ≤ phi E ∧ (ncomp E = 1 → HasLeaf E → ¬ IsLeafyEx E → 1 ≤ phi E)

/-- A smallest counterexample to `Good` in `𝒦`. -/
def MinCounter (H : Finset (Finset α)) : Prop :=
  InK H ∧ ¬ Good H ∧ ∀ K : Finset (Finset α), InK K → K.card < H.card → Good K

/-- `p` and `q` are incompatible in `K`: no `τ`-set of `K` contains both. -/
def Incomp (K : Finset (Finset α)) (p q : α) : Prop :=
  ∀ T : Finset α, IsTauSet K T → ¬ (p ∈ T ∧ q ∈ T)

theorem tau_le_card {E : Finset (Finset α)} {T : Finset α} (hT : IsTransversal E T) :
    tau E ≤ T.card := by
  unfold tau
  exact Nat.sInf_le ⟨T, hT, rfl⟩

theorem exists_tauSet {E : Finset (Finset α)} (hne : ∀ e ∈ E, e.Nonempty) :
    ∃ T : Finset α, IsTauSet E T ∧ T ⊆ verts E := by
  have hv : IsTransversal E (verts E) := by
    intro e he
    obtain ⟨x, hx⟩ := hne e he
    exact ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_biUnion.mpr ⟨e, he, hx⟩⟩⟩
  have hs : {k | ∃ T : Finset α, IsTransversal E T ∧ T.card = k}.Nonempty :=
    ⟨(verts E).card, ⟨verts E, hv, rfl⟩⟩
  have hm : tau E ∈ {k | ∃ T : Finset α, IsTransversal E T ∧ T.card = k} := by
    unfold tau
    exact Nat.sInf_mem hs
  rcases hm with ⟨T, hT, hcard⟩
  let U := T ∩ verts E
  have hU : IsTransversal E U := by
    intro e he
    obtain ⟨x, hx⟩ := hT e he
    have hx' : x ∈ e ∧ x ∈ T := Finset.mem_inter.mp hx
    exact ⟨x, Finset.mem_inter.mpr ⟨hx'.1,
      Finset.mem_inter.mpr ⟨hx'.2, Finset.mem_biUnion.mpr ⟨e, he, hx'.1⟩⟩⟩⟩
  have hU_le : U.card ≤ tau E := by
    calc
      U.card ≤ T.card := Finset.card_le_card Finset.inter_subset_left
      _ = tau E := hcard
  have htau_le : tau E ≤ U.card := tau_le_card hU
  have hEq : U.card = tau E := Nat.le_antisymm hU_le htau_le
  refine ⟨U, ?_, Finset.inter_subset_right⟩
  exact ⟨hU, hEq⟩

theorem tau_mono {E F : Finset (Finset α)} (hne : ∀ e ∈ E, e.Nonempty) (hFE : F ⊆ E) :
    tau F ≤ tau E := by
  obtain ⟨T, hT, hTv⟩ := exists_tauSet hne
  have hTF : IsTransversal F T := by
    intro e he
    exact hT.1 e (hFE he)
  calc
    tau F ≤ T.card := tau_le_card hTF
    _ = tau E := hT.2

lemma mem_verts_of_mem {E : Finset (Finset α)} {e : Finset α} (he : e ∈ E)
    {x : α} (hx : x ∈ e) : x ∈ verts E := by
  exact Finset.mem_biUnion.mpr ⟨e, he, hx⟩

theorem tau_union_of_disjoint {E F : Finset (Finset α)}
    (hE : ∀ e ∈ E, e.Nonempty) (hF : ∀ e ∈ F, e.Nonempty)
    (hdisj : Disjoint (verts E) (verts F)) :
    tau (E ∪ F) = tau E + tau F := by
  obtain ⟨TE, hTE, hTEv⟩ := exists_tauSet hE
  obtain ⟨TF, hTF, hTFv⟩ := exists_tauSet hF
  let T := TE ∪ TF
  have hdisjT : Disjoint TE TF := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxE hxF
    exact (Finset.disjoint_left.mp hdisj) (hTEv hxE) (hTFv hxF)
  have hTtrans : IsTransversal (E ∪ F) T := by
    intro e he
    rcases Finset.mem_union.mp he with heE | heF
    · obtain ⟨x, hx⟩ := hTE.1 e heE
      have hx' : x ∈ e ∧ x ∈ TE := Finset.mem_inter.mp hx
      exact ⟨x, Finset.mem_inter.mpr ⟨hx'.1, Finset.mem_union.mpr (Or.inl hx'.2)⟩⟩
    · obtain ⟨x, hx⟩ := hTF.1 e heF
      have hx' : x ∈ e ∧ x ∈ TF := Finset.mem_inter.mp hx
      exact ⟨x, Finset.mem_inter.mpr ⟨hx'.1, Finset.mem_union.mpr (Or.inr hx'.2)⟩⟩
  have hTcard : T.card = tau E + tau F := by
    dsimp [T]
    rw [Finset.card_union_of_disjoint hdisjT, hTE.2, hTF.2]
  have hupper : tau (E ∪ F) ≤ tau E + tau F := by
    calc
      tau (E ∪ F) ≤ T.card := tau_le_card hTtrans
      _ = tau E + tau F := hTcard
  have hne_union : ∀ e ∈ E ∪ F, e.Nonempty := by
    intro e he
    rcases Finset.mem_union.mp he with heE | heF
    · exact hE e heE
    · exact hF e heF
  obtain ⟨U, hU, _⟩ := exists_tauSet hne_union
  let A := U ∩ verts E
  let B := U ∩ verts F
  have hAtrans : IsTransversal E A := by
    intro e he
    obtain ⟨x, hx⟩ := hU.1 e (Finset.mem_union.mpr (Or.inl he))
    have hx' : x ∈ e ∧ x ∈ U := Finset.mem_inter.mp hx
    exact ⟨x, Finset.mem_inter.mpr ⟨hx'.1,
      Finset.mem_inter.mpr ⟨hx'.2, mem_verts_of_mem he hx'.1⟩⟩⟩
  have hBtrans : IsTransversal F B := by
    intro e he
    obtain ⟨x, hx⟩ := hU.1 e (Finset.mem_union.mpr (Or.inr he))
    have hx' : x ∈ e ∧ x ∈ U := Finset.mem_inter.mp hx
    exact ⟨x, Finset.mem_inter.mpr ⟨hx'.1,
      Finset.mem_inter.mpr ⟨hx'.2, mem_verts_of_mem he hx'.1⟩⟩⟩
  have hdisjAB : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxA hxB
    have hxA' : x ∈ U ∧ x ∈ verts E := Finset.mem_inter.mp hxA
    have hxB' : x ∈ U ∧ x ∈ verts F := Finset.mem_inter.mp hxB
    exact (Finset.disjoint_left.mp hdisj) hxA'.2 hxB'.2
  have hsub : A ∪ B ⊆ U := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxA | hxB
    · exact (Finset.mem_inter.mp hxA).1
    · exact (Finset.mem_inter.mp hxB).1
  have hcardAB : A.card + B.card ≤ U.card := by
    calc
      A.card + B.card = (A ∪ B).card := by
        rw [Finset.card_union_of_disjoint hdisjAB]
      _ ≤ U.card := Finset.card_le_card hsub
  have hlower : tau E + tau F ≤ tau (E ∪ F) := by
    calc
      tau E + tau F ≤ A.card + B.card :=
        Nat.add_le_add (tau_le_card hAtrans) (tau_le_card hBtrans)
      _ ≤ U.card := hcardAB
      _ = tau (E ∪ F) := hU.2
  exact Nat.le_antisymm hupper hlower

lemma verts_union (E F : Finset (Finset α)) :
    verts (E ∪ F) = verts E ∪ verts F := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨e, he, hxe⟩
    rcases Finset.mem_union.mp he with heE | heF
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨e, heE, hxe⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨e, heF, hxe⟩))
  · intro hx
    rcases Finset.mem_union.mp hx with hxE | hxF
    · rcases Finset.mem_biUnion.mp hxE with ⟨e, he, hxe⟩
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_union.mpr (Or.inl he), hxe⟩
    · rcases Finset.mem_biUnion.mp hxF with ⟨e, he, hxe⟩
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_union.mpr (Or.inr he), hxe⟩

lemma adj_mem_verts {E : Finset (Finset α)} {x y : α}
    (hxy : (adjGraph E).Adj x y) : y ∈ verts E := by
  have h' : x ≠ y ∧
      ((∃ e ∈ E, x ∈ e ∧ y ∈ e) ∨ (∃ e ∈ E, y ∈ e ∧ x ∈ e)) := by
    simpa only [adjGraph, SimpleGraph.fromRel_adj] using hxy
  rcases h'.2 with hxy | hyx
  · rcases hxy with ⟨e, he, hxe, hye⟩
    exact mem_verts_of_mem he hye
  · rcases hyx with ⟨e, he, hye, hxe⟩
    exact mem_verts_of_mem he hye

lemma adj_union_to_E {E F : Finset (Finset α)} (hdisj : Disjoint (verts E) (verts F))
    {x y : α} (hx : x ∈ verts E) (hxy : (adjGraph (E ∪ F)).Adj x y) :
    (adjGraph E).Adj x y := by
  have h' : x ≠ y ∧
      ((∃ e ∈ E ∪ F, x ∈ e ∧ y ∈ e) ∨ (∃ e ∈ E ∪ F, y ∈ e ∧ x ∈ e)) := by
    simpa only [adjGraph, SimpleGraph.fromRel_adj] using hxy
  rcases h' with ⟨hne, hxy | hyx⟩
  · rcases hxy with ⟨e, he, hxe, hye⟩
    rcases Finset.mem_union.mp he with heE | heF
    · have h'' : x ≠ y ∧
          ((∃ e ∈ E, x ∈ e ∧ y ∈ e) ∨ (∃ e ∈ E, y ∈ e ∧ x ∈ e)) :=
        ⟨hne, Or.inl ⟨e, heE, hxe, hye⟩⟩
      simpa only [adjGraph, SimpleGraph.fromRel_adj] using h''
    · have hxf : x ∈ verts F := mem_verts_of_mem heF hxe
      exact False.elim ((Finset.disjoint_left.mp hdisj) hx hxf)
  · rcases hyx with ⟨e, he, hye, hxe⟩
    rcases Finset.mem_union.mp he with heE | heF
    · have h'' : x ≠ y ∧
          ((∃ e ∈ E, x ∈ e ∧ y ∈ e) ∨ (∃ e ∈ E, y ∈ e ∧ x ∈ e)) :=
        ⟨hne, Or.inr ⟨e, heE, hye, hxe⟩⟩
      simpa only [adjGraph, SimpleGraph.fromRel_adj] using h''
    · have hxf : x ∈ verts F := mem_verts_of_mem heF hxe
      exact False.elim ((Finset.disjoint_left.mp hdisj) hx hxf)

lemma adj_E_to_union {E F : Finset (Finset α)} {x y : α}
    (hxy : (adjGraph E).Adj x y) : (adjGraph (E ∪ F)).Adj x y := by
  have h' : x ≠ y ∧
      ((∃ e ∈ E, x ∈ e ∧ y ∈ e) ∨ (∃ e ∈ E, y ∈ e ∧ x ∈ e)) := by
    simpa only [adjGraph, SimpleGraph.fromRel_adj] using hxy
  rcases h' with ⟨hne, hxy | hyx⟩
  · rcases hxy with ⟨e, he, hxe, hye⟩
    have h'' : x ≠ y ∧
        ((∃ e ∈ E ∪ F, x ∈ e ∧ y ∈ e) ∨ (∃ e ∈ E ∪ F, y ∈ e ∧ x ∈ e)) :=
      ⟨hne, Or.inl ⟨e, Finset.mem_union.mpr (Or.inl he), hxe, hye⟩⟩
    simpa only [adjGraph, SimpleGraph.fromRel_adj] using h''
  · rcases hyx with ⟨e, he, hye, hxe⟩
    have h'' : x ≠ y ∧
        ((∃ e ∈ E ∪ F, x ∈ e ∧ y ∈ e) ∨ (∃ e ∈ E ∪ F, y ∈ e ∧ x ∈ e)) :=
      ⟨hne, Or.inr ⟨e, Finset.mem_union.mpr (Or.inl he), hye, hxe⟩⟩
    simpa only [adjGraph, SimpleGraph.fromRel_adj] using h''

lemma reachable_mem_verts {E : Finset (Finset α)} {x y : α}
    (hxy : (adjGraph E).Reachable x y) (hx : x ∈ verts E) : y ∈ verts E := by
  rcases hxy with ⟨p⟩
  induction p with
  | nil => exact hx
  | cons hadj p ih =>
      exact ih (adj_mem_verts hadj)

lemma reachable_union_to_E {E F : Finset (Finset α)}
    (hdisj : Disjoint (verts E) (verts F)) {x y : α} (hx : x ∈ verts E)
    (hxy : (adjGraph (E ∪ F)).Reachable x y) : (adjGraph E).Reachable x y := by
  rcases hxy with ⟨p⟩
  induction p with
  | nil => exact ⟨SimpleGraph.Walk.nil⟩
  | cons hadj p ih =>
      have hadjE := adj_union_to_E hdisj hx hadj
      have hv := adj_mem_verts hadjE
      rcases ih hv with ⟨q⟩
      exact ⟨SimpleGraph.Walk.cons hadjE q⟩

lemma reachable_E_to_union {E F : Finset (Finset α)} {x y : α}
    (hxy : (adjGraph E).Reachable x y) : (adjGraph (E ∪ F)).Reachable x y := by
  rcases hxy with ⟨p⟩
  induction p with
  | nil => exact ⟨SimpleGraph.Walk.nil⟩
  | cons hadj p ih =>
      rcases ih with ⟨q⟩
      exact ⟨SimpleGraph.Walk.cons (adj_E_to_union hadj) q⟩

lemma component_image_ncard_left {E F : Finset (Finset α)}
    (hdisj : Disjoint (verts E) (verts F)) :
    ((adjGraph (E ∪ F)).connectedComponentMk '' (↑(verts E) : Set α)).ncard =
      ((adjGraph E).connectedComponentMk '' (↑(verts E) : Set α)).ncard := by
  let G := adjGraph (E ∪ F)
  let H := adjGraph E
  let s : Set H.ConnectedComponent := H.connectedComponentMk '' (↑(verts E) : Set α)
  let t : Set G.ConnectedComponent := G.connectedComponentMk '' (↑(verts E) : Set α)
  let rep : (c : H.ConnectedComponent) → c ∈ s → α := fun c hc =>
    Classical.choose (show ∃ x, x ∈ (↑(verts E) : Set α) ∧ H.connectedComponentMk x = c from by
      change c ∈ H.connectedComponentMk '' (↑(verts E) : Set α) at hc
      exact hc)
  let f : (c : H.ConnectedComponent) → c ∈ s → G.ConnectedComponent :=
    fun c hc => G.connectedComponentMk (rep c hc)
  have hrep : ∀ c (hc : c ∈ s),
      rep c hc ∈ (↑(verts E) : Set α) ∧ H.connectedComponentMk (rep c hc) = c := by
    intro c hc
    exact Classical.choose_spec (show ∃ x, x ∈ (↑(verts E) : Set α) ∧ H.connectedComponentMk x = c from by
      change c ∈ H.connectedComponentMk '' (↑(verts E) : Set α) at hc
      exact hc)
  have hfmem : ∀ c (hc : c ∈ s), f c hc ∈ t := by
    intro c hc
    exact ⟨rep c hc, (hrep c hc).1, rfl⟩
  have hfinj : ∀ a b (ha : a ∈ s) (hb : b ∈ s), f a ha = f b hb → a = b := by
    intro a b ha hb hab
    have ⟨hxa, hca⟩ := hrep a ha
    have ⟨hxb, hcb⟩ := hrep b hb
    have hr : G.Reachable (rep a ha) (rep b hb) :=
      SimpleGraph.ConnectedComponent.eq.mp hab
    have hrE : H.Reachable (rep a ha) (rep b hb) := reachable_union_to_E hdisj hxa hr
    have hEq : H.connectedComponentMk (rep a ha) = H.connectedComponentMk (rep b hb) :=
      SimpleGraph.ConnectedComponent.eq.mpr hrE
    calc
      a = H.connectedComponentMk (rep a ha) := hca.symm
      _ = H.connectedComponentMk (rep b hb) := hEq
      _ = b := hcb
  have hfsurj : ∀ b, b ∈ t → ∃ a, ∃ ha : a ∈ s, f a ha = b := by
    intro b hb
    change ∃ x, x ∈ (↑(verts E) : Set α) ∧ G.connectedComponentMk x = b at hb
    rcases hb with ⟨x, hx, hxb⟩
    let a := H.connectedComponentMk x
    have ha : a ∈ s := ⟨x, hx, rfl⟩
    refine ⟨a, ha, ?_⟩
    have ⟨hx', hxa⟩ := hrep a ha
    have hclass : H.connectedComponentMk (rep a ha) = H.connectedComponentMk x := by
      calc
        H.connectedComponentMk (rep a ha) = a := hxa
        _ = H.connectedComponentMk x := rfl
    have hr : H.Reachable (rep a ha) x := SimpleGraph.ConnectedComponent.eq.mp hclass
    have hr' : G.Reachable (rep a ha) x := reachable_E_to_union hr
    have hcomp : G.connectedComponentMk (rep a ha) = G.connectedComponentMk x :=
      SimpleGraph.ConnectedComponent.eq.mpr hr'
    calc
      f a ha = G.connectedComponentMk (rep a ha) := rfl
      _ = G.connectedComponentMk x := hcomp
      _ = b := hxb
  change t.ncard = s.ncard
  exact (Set.ncard_congr f hfmem hfinj hfsurj).symm

theorem ncomp_union_of_disjoint {E F : Finset (Finset α)}
    (hdisj : Disjoint (verts E) (verts F)) :
    ncomp (E ∪ F) = ncomp E + ncomp F := by
  let G := adjGraph (E ∪ F)
  let sE : Set G.ConnectedComponent := G.connectedComponentMk '' (↑(verts E) : Set α)
  let sF : Set G.ConnectedComponent := G.connectedComponentMk '' (↑(verts F) : Set α)
  have hverts : verts (E ∪ F) = verts E ∪ verts F := verts_union E F
  have hdecomp : G.connectedComponentMk '' (↑(verts (E ∪ F)) : Set α) = sE ∪ sF := by
    rw [hverts]
    simp only [Finset.coe_union, Set.image_union, sE, sF]
  have hdisjComp : Disjoint sE sF := by
    refine Set.disjoint_left.mpr ?_
    intro c hcE hcF
    change ∃ x, x ∈ (↑(verts E) : Set α) ∧ G.connectedComponentMk x = c at hcE
    change ∃ y, y ∈ (↑(verts F) : Set α) ∧ G.connectedComponentMk y = c at hcF
    rcases hcE with ⟨x, hx, hxc⟩
    rcases hcF with ⟨y, hy, hyc⟩
    have hclass : G.connectedComponentMk x = G.connectedComponentMk y := hxc.trans hyc.symm
    have hreach : G.Reachable x y := SimpleGraph.ConnectedComponent.eq.mp hclass
    have hreachE : (adjGraph E).Reachable x y := reachable_union_to_E hdisj hx hreach
    have hyE : y ∈ verts E := reachable_mem_verts hreachE hx
    exact (Finset.disjoint_left.mp hdisj) hyE hy
  have hcountE := component_image_ncard_left (E := E) (F := F) hdisj
  have hdisjFE : Disjoint (verts F) (verts E) := hdisj.symm
  have hcountF0 := component_image_ncard_left (E := F) (F := E) hdisjFE
  have hgraph : adjGraph (F ∪ E) = G := by
    dsimp [G]
    rw [Finset.union_comm]
  rw [hgraph] at hcountF0
  unfold ncomp
  rw [hdecomp, Set.ncard_union_eq hdisjComp, hcountE, ← hcountF0]

theorem phi_singleton {e : Finset α} (he : e.card = 3) :
    phi ({e} : Finset (Finset α)) = 0 := by
  have hverts : verts ({e} : Finset (Finset α)) = e := by
    simp [verts]
  have he_nonempty : e.Nonempty := by
    apply Finset.card_pos.mp
    omega
  obtain ⟨x, hx⟩ := he_nonempty
  have htrans : IsTransversal ({e} : Finset (Finset α)) ({x} : Finset α) := by
    intro f hf
    have hfe : f = e := Finset.mem_singleton.mp hf
    subst f
    exact ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_singleton.mpr rfl⟩⟩
  have htau_upper : tau ({e} : Finset (Finset α)) ≤ 1 := by
    unfold tau
    exact Nat.sInf_le ⟨{x}, htrans, by simp⟩
  have hs : {k | ∃ T : Finset α, IsTransversal ({e} : Finset (Finset α)) T ∧ T.card = k}.Nonempty :=
    ⟨1, ⟨{x}, htrans, by simp⟩⟩
  have hmem : tau ({e} : Finset (Finset α)) ∈
      {k | ∃ T : Finset α, IsTransversal ({e} : Finset (Finset α)) T ∧ T.card = k} := by
    unfold tau
    exact Nat.sInf_mem hs
  rcases hmem with ⟨T, hT, hTcard⟩
  have hT_nonempty : T.Nonempty := by
    obtain ⟨y, hy⟩ := hT e (by simp)
    exact ⟨y, (Finset.mem_inter.mp hy).2⟩
  have htau_lower : 1 ≤ tau ({e} : Finset (Finset α)) := by
    rw [← hTcard]
    have hp : 0 < T.card := Finset.card_pos.mpr hT_nonempty
    omega
  have htau : tau ({e} : Finset (Finset α)) = 1 := Nat.le_antisymm htau_upper htau_lower
  have hncomp : ncomp ({e} : Finset (Finset α)) = 1 := by
    rw [ncomp, hverts]
    have himage :
        (adjGraph ({e} : Finset (Finset α))).connectedComponentMk '' (↑e : Set α) =
          { (adjGraph ({e} : Finset (Finset α))).connectedComponentMk x } := by
      ext z
      constructor
      · intro hz
        change ∃ y, y ∈ (↑e : Set α) ∧
          (adjGraph ({e} : Finset (Finset α))).connectedComponentMk y = z at hz
        rcases hz with ⟨y, hy, hzy⟩
        subst z
        apply Set.mem_singleton_iff.mpr
        by_cases hyx : y = x
        · subst y
          rfl
        · have hadj : (adjGraph ({e} : Finset (Finset α))).Adj y x := by
            have hrel : y ≠ x ∧
                ((∃ f ∈ ({e} : Finset (Finset α)), y ∈ f ∧ x ∈ f) ∨
                  (∃ f ∈ ({e} : Finset (Finset α)), x ∈ f ∧ y ∈ f)) :=
              ⟨hyx, Or.inl ⟨e, by simp, hy, hx⟩⟩
            simpa only [adjGraph, SimpleGraph.fromRel_adj] using hrel
          have hreach : (adjGraph ({e} : Finset (Finset α))).Reachable y x :=
            ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩
          exact SimpleGraph.ConnectedComponent.eq.mpr hreach
      · intro hz
        have hz' := Set.mem_singleton_iff.mp hz
        subst z
        exact ⟨x, hx, rfl⟩
    rw [himage]
    simp
  have hverts_card : (verts ({e} : Finset (Finset α))).card = 3 := by
    rw [hverts]
    exact he
  have hedge_card : ({e} : Finset (Finset α)).card = 1 := Finset.card_singleton e
  unfold phi
  rw [hverts_card, hedge_card, hncomp, htau]
  norm_num

/-- The neighbours of `y`: the vertices other than `y` on edges through `y`. -/
def nbrs (E : Finset (Finset α)) (y : α) : Finset α :=
  ((E.filter (y ∈ ·)).biUnion id).erase y

theorem card_nbrs_le {E : Finset (Finset α)} (hE : IsL3 E) (y : α) :
    (nbrs E y).card ≤ 2 * deg E y := by
  let A := E.filter (y ∈ ·)
  have hsub : nbrs E y ⊆ A.biUnion (fun e => e.erase y) := by
    intro x hx
    rcases Finset.mem_erase.mp hx with ⟨hxy, hxA⟩
    rcases Finset.mem_biUnion.mp hxA with ⟨e, heA, hxe⟩
    exact Finset.mem_biUnion.mpr ⟨e, heA, Finset.mem_erase.mpr ⟨hxy, hxe⟩⟩
  calc
    (nbrs E y).card ≤ (A.biUnion (fun e => e.erase y)).card := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ A, (e.erase y).card := Finset.card_biUnion_le
    _ ≤ ∑ e ∈ A, 2 := Finset.sum_le_sum fun e he => by
      have heE : e ∈ E := (Finset.mem_filter.mp he).1
      have hye : y ∈ e := (Finset.mem_filter.mp he).2
      have hcard : e.card = 3 := hE.card3 e heE
      simp [Finset.card_erase_of_mem hye, hcard]
    _ = 2 * deg E y := by
      simp [A, deg, Nat.mul_comm]

theorem card_eq_card_del_add_deg (E : Finset (Finset α)) (y : α) :
    E.card = (del E {y}).card + deg E y := by
  have hdel : del E {y} = E.filter (fun e => y ∉ e) := by
    ext e
    simp [del]
  let A := E.filter (fun e => y ∈ e)
  let B := E.filter (fun e => y ∉ e)
  have hdisj : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro e heA heB
    exact (Finset.mem_filter.mp heB).2 (Finset.mem_filter.mp heA).2
  have hunion : A ∪ B = E := by
    ext e
    by_cases hye : y ∈ e <;> simp [A, B, hye]
  have hsplit : E.card = A.card + B.card := by
    calc
      E.card = (A ∪ B).card := congrArg Finset.card hunion.symm
      _ = A.card + B.card := Finset.card_union_of_disjoint hdisj
  calc
    E.card = A.card + B.card := hsplit
    _ = (del E {y}).card + deg E y := by
      simp [A, B, deg, hdel, Nat.add_comm]

theorem card_verts_del {E : Finset (Finset α)} {y : α} (hy : y ∈ verts E) :
    (verts E).card =
      (verts (del E {y})).card + 1 + ((verts E \ verts (del E {y})).erase y).card := by
  let V := verts E
  let W := verts (del E {y})
  let D := V \ W
  have hsub : W ⊆ V := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨e, he, hxe⟩
    exact Finset.mem_biUnion.mpr ⟨e, (Finset.mem_filter.mp he).1, hxe⟩
  have hyW : y ∉ W := by
    intro hyW
    rcases Finset.mem_biUnion.mp hyW with ⟨e, he, hye⟩
    exact (Finset.disjoint_left.mp (Finset.mem_filter.mp he).2) hye (by simp)
  have hyD : y ∈ D := Finset.mem_sdiff.mpr ⟨hy, hyW⟩
  have hdisj : Disjoint W D := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxW hxD
    exact (Finset.mem_sdiff.mp hxD).2 hxW
  have hunion : W ∪ D = V := by
    ext x
    simp only [Finset.mem_union, D, Finset.mem_sdiff]
    constructor
    · rintro (hxW | ⟨hxV, hxnotW⟩)
      · exact hsub hxW
      · exact hxV
    · intro hxV
      by_cases hxW : x ∈ W
      · exact Or.inl hxW
      · exact Or.inr ⟨hxV, hxW⟩
  have hcard : V.card = W.card + D.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hcardErase : D.card = 1 + (D.erase y).card := by
    have hpos : 0 < D.card := Finset.card_pos.mpr ⟨y, hyD⟩
    rw [Finset.card_erase_of_mem hyD]
    omega
  dsimp [V, W, D] at hcard hcardErase ⊢
  rw [hcard, hcardErase]
  omega

theorem lost_subset_nbrs (E : Finset (Finset α)) (y : α) :
    (verts E \ verts (del E {y})).erase y ⊆ nbrs E y := by
  intro x hx
  rcases Finset.mem_erase.mp hx with ⟨hxy, hxDiff⟩
  have hxE : x ∈ verts E := (Finset.mem_sdiff.mp hxDiff).1
  have hxNotDel : x ∉ verts (del E {y}) := (Finset.mem_sdiff.mp hxDiff).2
  rcases Finset.mem_biUnion.mp hxE with ⟨e, he, hxe⟩
  have hye : y ∈ e := by
    by_contra hny
    have heDisj : Disjoint e ({y} : Finset α) := by
      refine Finset.disjoint_left.mpr ?_
      intro z hz hzY
      have hzy : z = y := Finset.mem_singleton.mp hzY
      subst z
      exact hny hz
    have heDel : e ∈ del E {y} := Finset.mem_filter.mpr ⟨he, heDisj⟩
    exact hxNotDel (Finset.mem_biUnion.mpr ⟨e, heDel, hxe⟩)
  change x ∈ ((E.filter (y ∈ ·)).biUnion id).erase y
  exact Finset.mem_erase.mpr ⟨hxy, Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hye⟩, hxe⟩⟩

theorem one_le_deg {E : Finset (Finset α)} {y : α} (hy : y ∈ verts E) :
    1 ≤ deg E y := by
  rcases Finset.mem_biUnion.mp hy with ⟨e, he, hye⟩
  have hnonempty : (E.filter (y ∈ ·)).Nonempty :=
    ⟨e, Finset.mem_filter.mpr ⟨he, hye⟩⟩
  unfold deg
  have hp : 0 < (E.filter (y ∈ ·)).card := Finset.card_pos.mpr hnonempty
  omega

theorem phi_union_of_disjoint {E F : Finset (Finset α)}
    (hE : ∀ e ∈ E, e.Nonempty) (hF : ∀ e ∈ F, e.Nonempty)
    (hdisj : Disjoint (verts E) (verts F)) :
    phi (E ∪ F) = phi E + phi F := by
  have hdisjEF : Disjoint E F := by
    refine Finset.disjoint_left.mpr ?_
    intro e heE heF
    obtain ⟨x, hx⟩ := hE e heE
    have hxE := mem_verts_of_mem heE hx
    have hxF := mem_verts_of_mem heF hx
    exact (Finset.disjoint_left.mp hdisj) hxE hxF
  have hcardV : (verts E ∪ verts F).card = (verts E).card + (verts F).card :=
    Finset.card_union_of_disjoint hdisj
  have hcardE : (E ∪ F).card = E.card + F.card :=
    Finset.card_union_of_disjoint hdisjEF
  unfold phi
  rw [verts_union, hcardV, hcardE, ncomp_union_of_disjoint hdisj,
    tau_union_of_disjoint hE hF hdisj]
  push_cast
  ring_nf


theorem deg_mono {E F : Finset (Finset α)} (h : E ⊆ F) (v : α) : deg E v ≤ deg F v := by
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem No3Reg.mono {E F : Finset (Finset α)} (hE : No3Reg E) (hFE : F ⊆ E) : No3Reg F :=
  fun Q hQF hQne => hE Q (hQF.trans hFE) hQne

theorem No3Reg_insert_of_deg_lt_three {K : Finset (Finset α)} (hK : No3Reg K)
    {f : Finset α} {w : α} (hwf : w ∈ f) (hdeg : deg (insert f K) w < 3) :
    No3Reg (insert f K) := by
  intro Q hQ hQne
  by_cases hfQ : f ∈ Q
  · refine ⟨w, mem_verts_of_mem hfQ hwf, ?_⟩
    have hle : deg Q w ≤ deg (insert f K) w := deg_mono hQ w
    omega
  · refine hK Q ?_ hQne
    intro e he
    exact (Finset.mem_insert.mp (hQ he)).resolve_left (fun h => hfQ (h ▸ he))

theorem No3Reg_insert_of_fresh {K : Finset (Finset α)} (hK : No3Reg K)
    {f : Finset α} {w : α} (hwf : w ∈ f) (hw : w ∉ verts K) :
    No3Reg (insert f K) := by
  apply No3Reg_insert_of_deg_lt_three hK hwf
  have hsub : (insert f K).filter (w ∈ ·) ⊆ {f} := by
    intro e he
    obtain ⟨heI, hwe⟩ := Finset.mem_filter.mp he
    rcases Finset.mem_insert.mp heI with rfl | heK
    · exact Finset.mem_singleton_self _
    · exact (hw (mem_verts_of_mem heK hwe)).elim
  have hle : deg (insert f K) w ≤ 1 := by
    simpa [deg] using Finset.card_le_card hsub
  omega

theorem InK.mono {E F : Finset (Finset α)} (hE : InK E) (hFE : F ⊆ E) : InK F := by
  rcases hE with ⟨hL, hF, hR⟩
  refine ⟨⟨fun e he => hL.card3 e (hFE he),
    fun e he f hf hef => hL.linear e (hFE he) f (hFE hf) hef⟩, ?_, hR.mono hFE⟩
  intro g hg ⟨h0, h1, h2, h3, h4⟩
  exact hF g hg ⟨hFE h0, hFE h1, hFE h2, hFE h3, hFE h4⟩

theorem InK.edges_nonempty {E : Finset (Finset α)} (hE : InK E) :
    ∀ e ∈ E, e.Nonempty := by
  intro e he
  have hc := hE.1.card3 e he
  exact Finset.card_pos.mp (by omega)

theorem phi_empty : phi (∅ : Finset (Finset α)) = 0 := by
  have hτ : tau (∅ : Finset (Finset α)) = 0 := by
    have hle : tau (∅ : Finset (Finset α)) ≤ 0 :=
      tau_le_card (E := ∅) (T := ∅) (by intro e he; simp at he)
    omega
  simp [phi, verts, ncomp, hτ]

theorem good_empty : Good (∅ : Finset (Finset α)) := by
  refine ⟨by rw [phi_empty], fun hc => ?_⟩
  simp [ncomp, verts] at hc

theorem MinCounter.nonempty {H : Finset (Finset α)} (hH : MinCounter H) : H.Nonempty := by
  by_contra hn
  have hEq : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  exact hH.2.1 (hEq ▸ good_empty)

theorem MinCounter.phi_nonneg_lt {H K : Finset (Finset α)} (hH : MinCounter H)
    (hK : InK K) (hlt : K.card < H.card) : 0 ≤ phi K :=
  (hH.2.2 K hK hlt).1

theorem good_of_no_minCounter
    (h : ∀ E : Finset (Finset α), ¬ MinCounter E)
    (E : Finset (Finset α)) (hE : InK E) : Good E := by
  classical
  by_contra hbad
  let P : ℕ → Prop := fun n => ∃ K : Finset (Finset α), InK K ∧ ¬ Good K ∧ K.card = n
  have hP : ∃ n, P n := ⟨E.card, E, hE, hbad, rfl⟩
  obtain ⟨K, hKK, hKbad, hKcard⟩ := Nat.find_spec hP
  have hKmin : MinCounter K := by
    refine ⟨hKK, hKbad, ?_⟩
    intro L hLK hLc
    by_contra hL
    have hLP : P L.card := ⟨L, hLK, hL, rfl⟩
    have hleast : Nat.find hP ≤ L.card := Nat.find_min' hP hLP
    omega
  exact (h K hKmin).elim

theorem nonneg_of_no_minCounter
    (h : ∀ E : Finset (Finset α), ¬ MinCounter E)
    (E : Finset (Finset α)) (hE : InK E) : 0 ≤ phi E :=
  (good_of_no_minCounter h E hE).1

theorem tau_del_le {K : Finset (Finset α)} (hne : ∀ e ∈ K, e.Nonempty) (y : α) :
    tau (del K {y}) ≤ tau K := by
  apply tau_mono hne
  intro e he
  exact (Finset.mem_filter.mp he).1

theorem one_le_ncomp {E : Finset (Finset α)} (hne : ∀ e ∈ E, e.Nonempty)
    (hE : E.Nonempty) : 1 ≤ ncomp E := by
  classical
  unfold ncomp
  obtain ⟨e, heE⟩ := hE
  obtain ⟨x, hx⟩ := hne e heE
  have hxv : x ∈ verts E := mem_verts_of_mem heE hx
  have hfin : ((adjGraph E).connectedComponentMk '' (↑(verts E) : Set α)).Finite :=
    (Finset.finite_toSet (verts E)).image _
  have hne' : ((adjGraph E).connectedComponentMk '' (↑(verts E) : Set α)).Nonempty := by
    refine ⟨(adjGraph E).connectedComponentMk x, ?_⟩
    exact ⟨x, hxv, rfl⟩
  exact Nat.succ_le_iff.mpr ((Set.ncard_pos hfin).2 hne')

theorem tau_le_tau_del_add_one {K : Finset (Finset α)} (hne : ∀ e ∈ K, e.Nonempty)
    (y : α) : tau K ≤ tau (del K {y}) + 1 := by
  classical
  have hdelne : ∀ e ∈ del K {y}, e.Nonempty := by
    intro e he
    exact hne e (Finset.mem_filter.mp he).1
  obtain ⟨T, hT, _⟩ := exists_tauSet hdelne
  have htrans : IsTransversal K (insert y T) := by
    intro e he
    by_cases hy : y ∈ e
    · exact ⟨y, by simp [hy]⟩
    · have hde : e ∈ del K {y} := by simp [del, he, hy]
      obtain ⟨x, hx⟩ := hT.1 e hde
      refine ⟨x, Finset.mem_inter.mpr ?_⟩
      rcases Finset.mem_inter.mp hx with ⟨hxe, hxT⟩
      exact ⟨hxe, Finset.mem_insert_of_mem hxT⟩
  calc
    tau K ≤ (insert y T).card := tau_le_card htrans
    _ ≤ T.card + 1 := Finset.card_insert_le _ _
    _ = tau (del K {y}) + 1 := by rw [hT.2]

theorem tau_del_of_forced {K : Finset (Finset α)} (hne : ∀ e ∈ K, e.Nonempty) {y : α}
    (hy : ∀ T : Finset α, IsTauSet K T → y ∉ T) :
    tau (del K {y}) = tau K := by
  classical
  apply le_antisymm (tau_del_le hne y)
  by_contra hnot
  have hlt : tau (del K {y}) < tau K := Nat.lt_of_not_ge hnot
  have hstep := tau_le_tau_del_add_one hne y
  have heq : tau K = tau (del K {y}) + 1 := by omega
  have hdelne : ∀ e ∈ del K {y}, e.Nonempty := by
    intro e he
    exact hne e (Finset.mem_filter.mp he).1
  obtain ⟨T, hT, hTsub⟩ := exists_tauSet hdelne
  have hyV : y ∉ verts (del K {y}) := by
    intro hyv
    change y ∈ (del K {y}).biUnion id at hyv
    rcases Finset.mem_biUnion.mp hyv with ⟨e, he, hye⟩
    have hdis : Disjoint e ({y} : Finset α) := (Finset.mem_filter.mp he).2
    have hyne : y ∉ e := by simpa using hdis
    exact hyne hye
  have hyT : y ∉ T := fun hyt => hyV (hTsub hyt)
  have htrans : IsTransversal K (insert y T) := by
    intro e he
    by_cases hyE : y ∈ e
    · exact ⟨y, by simp [hyE]⟩
    · have hde : e ∈ del K {y} := by simp [del, he, hyE]
      obtain ⟨x, hx⟩ := hT.1 e hde
      refine ⟨x, Finset.mem_inter.mpr ?_⟩
      rcases Finset.mem_inter.mp hx with ⟨hxe, hxT⟩
      exact ⟨hxe, Finset.mem_insert_of_mem hxT⟩
  have hcard : (insert y T).card = tau K := by
    simp [hyT, hT.2]
    omega
  exact (hy (insert y T) ⟨htrans, hcard⟩) (Finset.mem_insert_self y T)

theorem IsL3_insert {K : Finset (Finset α)} (hK : IsL3 K) {f : Finset α}
    (hf : f.card = 3) (hlin : ∀ e ∈ K, (e ∩ f).card ≤ 1) : IsL3 (insert f K) := by
  refine ⟨?_, ?_⟩
  · intro e he
    rcases Finset.mem_insert.mp he with heq | heK
    · subst e
      exact hf
    · exact hK.card3 e heK
  · intro e₁ he₁ e₂ he₂ hne
    rcases Finset.mem_insert.mp he₁ with he₁new | he₁old
    · subst e₁
      rcases Finset.mem_insert.mp he₂ with he₂new | he₂old
      · subst e₂
        exact (hne rfl).elim
      · simpa [Finset.inter_comm] using hlin e₂ he₂old
    · rcases Finset.mem_insert.mp he₂ with he₂new | he₂old
      · subst e₂
        simpa [Finset.inter_comm] using hlin e₁ he₁old
      · exact hK.linear e₁ he₁old e₂ he₂old hne

private lemma mem_verts_iff_exists {E : Finset (Finset α)} {x : α} :
    x ∈ verts E ↔ ∃ e ∈ E, x ∈ e := by
  simp [verts]

omit [DecidableEq α] in
private lemma adjGraph_adj_iff {E : Finset (Finset α)} {x y : α} :
    (adjGraph E).Adj x y ↔ x ≠ y ∧ ∃ e ∈ E, x ∈ e ∧ y ∈ e := by
  rw [adjGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · obtain ⟨e, he, hy, hx⟩ := h
      exact ⟨hne, e, he, hx, hy⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

private lemma all_edges_nonempty_insert {K : Finset (Finset α)} {f : Finset α}
    (hf : f.Nonempty) (hK : ∀ e ∈ K, e.Nonempty) : ∀ e ∈ insert f K, e.Nonempty := by
  intro e he
  rcases Finset.mem_insert.mp he with rfl | he
  · exact hf
  · exact hK e he

private lemma all_edges_nonempty_of_l3 {K : Finset (Finset α)} (hK : IsL3 K) :
    ∀ e ∈ K, e.Nonempty := by
  intro e he
  rw [← Finset.card_pos, hK.card3 e he]
  decide

private lemma tauSet_nonempty_of_edges_nonempty {K : Finset (Finset α)}
    (hne : ∀ e ∈ K, e.Nonempty) : ∃ T : Finset α, IsTauSet K T := by
  let S : Set ℕ := {k | ∃ T : Finset α, IsTransversal K T ∧ T.card = k}
  have hS : S.Nonempty := by
    refine ⟨(verts K).card, verts K, ?_, rfl⟩
    intro e he
    obtain ⟨x, hx⟩ := hne e he
    exact ⟨x, Finset.mem_inter.mpr ⟨hx, mem_verts_iff_exists.mpr ⟨e, he, hx⟩⟩⟩
  change sInf S ∈ S
  exact Nat.sInf_mem hS

private lemma tauSet_of_transversal_of_card_le {K : Finset (Finset α)} {T : Finset α}
    (hT : IsTransversal K T) (hcard : T.card ≤ tau K) : IsTauSet K T ∧ T ⊆ verts K := by
  have hmin (U : Finset α) (hU : IsTransversal K U) : tau K ≤ U.card := by
    unfold tau
    refine Nat.sInf_le ?_
    exact ⟨U, hU, rfl⟩
  have hI : IsTransversal K (T ∩ verts K) := by
    intro e he
    obtain ⟨x, hx⟩ := hT e he
    obtain ⟨hxe, hxT⟩ := Finset.mem_inter.mp hx
    exact ⟨x, Finset.mem_inter.mpr ⟨hxe,
      Finset.mem_inter.mpr ⟨hxT, mem_verts_iff_exists.mpr ⟨e, he, hxe⟩⟩⟩⟩
  have heq : T ∩ verts K = T :=
    Finset.eq_of_subset_of_card_le (fun _ hx => (Finset.mem_inter.mp hx).1)
      (hcard.trans (hmin _ hI))
  refine ⟨⟨hT, hcard.antisymm (hmin _ hT)⟩, ?_⟩
  intro x hx
  have hx' : x ∈ T ∩ verts K := heq.symm ▸ hx
  exact (Finset.mem_inter.mp hx').2

private lemma fresh_triple_data {K : Finset (Finset α)} {a b c : α} (hK : IsL3 K)
    (ha : a ∈ verts K) (hb : b ∈ verts K) (hab : a ≠ b) (hc : c ∉ verts K)
    (hn : ∀ e ∈ K, ¬ (a ∈ e ∧ b ∈ e)) :
    IsL3 (insert {a, b, c} K) ∧ ({a, b, c} : Finset α) ∉ K ∧
      ({a, b, c} : Finset α) ∪ verts K = insert c (verts K) := by
  have hac : a ≠ c := fun h => hc (h ▸ ha)
  have hbc : b ≠ c := fun h => hc (h ▸ hb)
  have hcard : ({a, b, c} : Finset α).card = 3 := by
    have ha' : a ∉ ({b, c} : Finset α) := by simp [hab, hac]
    have hb' : b ∉ ({c} : Finset α) := by simp [hbc]
    rw [Finset.card_insert_of_notMem ha', Finset.card_insert_of_notMem hb',
      Finset.card_singleton]
  have hlin : ∀ e ∈ K, (e ∩ ({a, b, c} : Finset α)).card ≤ 1 := by
    intro e he
    have hc' : c ∉ e := fun h => hc (mem_verts_iff_exists.mpr ⟨e, he, h⟩)
    rw [Finset.card_le_one]
    intro x hx y hy
    obtain ⟨hxe, hxt⟩ := Finset.mem_inter.mp hx
    obtain ⟨hye, hyt⟩ := Finset.mem_inter.mp hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxt hyt
    rcases hxt with rfl | rfl | rfl <;> rcases hyt with rfl | rfl | rfl
    all_goals
      first
      | rfl
      | exact (hc' (by assumption)).elim
      | exact (hn e he ⟨by assumption, by assumption⟩).elim
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact hcard
      · exact hK.card3 e he
    · intro e he d hd hed
      rcases Finset.mem_insert.mp he with rfl | he
      · rcases Finset.mem_insert.mp hd with rfl | hd
        · exact (hed rfl).elim
        · rw [Finset.inter_comm]
          exact hlin d hd
      · rcases Finset.mem_insert.mp hd with rfl | hd
        · exact hlin e he
        · exact hK.linear e he d hd hed
  · exact fun he => hc (mem_verts_iff_exists.mpr ⟨{a, b, c}, he, by simp⟩)
  · ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((rfl | rfl | rfl) | hx)
      · exact Or.inr ha
      · exact Or.inr hb
      · exact Or.inl rfl
      · exact Or.inr hx
    · rintro (rfl | hx)
      · exact Or.inl (Or.inr (Or.inr rfl))
      · exact Or.inr hx

theorem reachable_of_ncomp_one {E : Finset (Finset α)} (hc : ncomp E = 1) {x z : α}
    (hx : x ∈ verts E) (hz : z ∈ verts E) : (adjGraph E).Reachable x z := by
  unfold ncomp at hc
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp hc
  have hx' : (adjGraph E).connectedComponentMk x ∈
      (adjGraph E).connectedComponentMk '' (↑(verts E) : Set α) := ⟨x, hx, rfl⟩
  have hz' : (adjGraph E).connectedComponentMk z ∈
      (adjGraph E).connectedComponentMk '' (↑(verts E) : Set α) := ⟨z, hz, rfl⟩
  rw [hc, Set.mem_singleton_iff] at hx' hz'
  exact SimpleGraph.ConnectedComponent.eq.mp (hx'.trans hz'.symm)

theorem reachable_of_mem_edge {E : Finset (Finset α)} {e : Finset α} (he : e ∈ E)
    {z w : α} (hz : z ∈ e) (hw : w ∈ e) : (adjGraph E).Reachable z w := by
  by_cases h : z = w
  · subst w
    exact SimpleGraph.Reachable.refl z
  · exact (adjGraph_adj_iff.mpr ⟨h, e, he, hz, hw⟩).reachable

theorem ncomp_eq_one_of_reachable {E : Finset (Finset α)} {a : α} (ha : a ∈ verts E)
    (h : ∀ v ∈ verts E, (adjGraph E).Reachable a v) : ncomp E = 1 := by
  have hImage : (adjGraph E).connectedComponentMk '' (↑(verts E) : Set α) =
      {(adjGraph E).connectedComponentMk a} := by
    ext c
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact Set.mem_singleton_iff.mpr (SimpleGraph.ConnectedComponent.eq.mpr (h v hv).symm)
    · intro hc
      exact ⟨a, ha, (Set.mem_singleton_iff.mp hc).symm⟩
  rw [ncomp, hImage, Set.ncard_singleton]

theorem verts_insert (K : Finset (Finset α)) (f : Finset α) :
    verts (insert f K) = f ∪ verts K := by
  unfold verts
  rw [Finset.biUnion_insert, id_eq]

theorem reachable_insert_of_reachable {K : Finset (Finset α)} {f : Finset α} {x z : α}
    (h : (adjGraph K).Reachable x z) : (adjGraph (insert f K)).Reachable x z := by
  apply SimpleGraph.Reachable.mono _ h
  intro a b hab
  obtain ⟨hne, e, he, ha, hb⟩ := adjGraph_adj_iff.mp hab
  exact adjGraph_adj_iff.mpr ⟨hne, e, Finset.mem_insert_of_mem he, ha, hb⟩

theorem mem_verts_of_two_edges {K : Finset (Finset α)} {e s t : Finset α} {w : α}
    (hs : s ∈ insert e K) (ht : t ∈ insert e K) (hst : s ≠ t) (hws : w ∈ s) (hwt : w ∈ t) :
    w ∈ verts K := by
  by_cases hse : s = e
  · rcases Finset.mem_insert.mp ht with hte | ht'
    · exact (hst (hse.trans hte.symm)).elim
    · exact mem_verts_iff_exists.mpr ⟨t, ht', hwt⟩
  · exact mem_verts_iff_exists.mpr ⟨s, (Finset.mem_insert.mp hs).resolve_left hse, hws⟩

theorem exists_nbr_reachable_del {E : Finset (Finset α)} {y z : α}
    (hzy : (adjGraph E).Reachable z y) (hne : z ≠ y) :
    ∃ u ∈ nbrs E y, (adjGraph (del E {y})).Reachable z u := by
  obtain ⟨walk⟩ := hzy
  induction walk with
  | nil => exact (hne rfl).elim
  | @cons a b c hab _ ih =>
    obtain ⟨hab', e, he, ha, hb⟩ := adjGraph_adj_iff.mp hab
    by_cases hce : c ∈ e
    · refine ⟨a, ?_, SimpleGraph.Reachable.refl a⟩
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_biUnion.mpr
        ⟨e, Finset.mem_filter.mpr ⟨he, hce⟩, ha⟩⟩
    · have hbc : b ≠ c := fun h => hce (h ▸ hb)
      have hed : e ∈ del E {c} := by
        refine Finset.mem_filter.mpr ⟨he, Finset.disjoint_left.mpr ?_⟩
        intro x hx hxc
        exact hce (Finset.mem_singleton.mp hxc ▸ hx)
      obtain ⟨u, hu, hbu⟩ := ih hbc
      exact ⟨u, hu, (adjGraph_adj_iff.mpr ⟨hab', e, hed, ha, hb⟩).reachable.trans hbu⟩

theorem exists_split {E : Finset (Finset α)} (h2 : 2 ≤ ncomp E) :
    ∃ E₁ E₂ : Finset (Finset α), E₁ ∪ E₂ = E ∧ Disjoint E₁ E₂ ∧
      Disjoint (verts E₁) (verts E₂) ∧ E₁.Nonempty ∧ E₂.Nonempty := by
  classical
  have hlt : 1 < ((adjGraph E).connectedComponentMk '' (↑(verts E) : Set α)).ncard := h2
  obtain ⟨c, hc, d, hd, hcd⟩ :=
    (Set.one_lt_ncard ((Finset.finite_toSet (verts E)).image _)).mp hlt
  obtain ⟨x, hx, rfl⟩ := hc
  obtain ⟨y, hy, rfl⟩ := hd
  have hxy : ¬ (adjGraph E).Reachable x y :=
    fun h => hcd (SimpleGraph.ConnectedComponent.eq.mpr h)
  let P (e : Finset α) : Prop := ∃ z ∈ e, (adjGraph E).Reachable x z
  refine ⟨E.filter P, E.filter (fun e => ¬ P e), ?_, ?_, ?_, ?_, ?_⟩
  · ext e
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (he | he)
      · exact he.1
      · exact he.1
    · intro he
      by_cases h : P e
      · exact Or.inl ⟨he, h⟩
      · exact Or.inr ⟨he, h⟩
  · refine Finset.disjoint_left.mpr ?_
    intro e he hf
    exact (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp he).2
  · refine Finset.disjoint_left.mpr ?_
    intro z hz₁ hz₂
    obtain ⟨e, he, hze⟩ := mem_verts_iff_exists.mp hz₁
    obtain ⟨f, hf, hzf⟩ := mem_verts_iff_exists.mp hz₂
    obtain ⟨heE, v, hve, hxv⟩ := Finset.mem_filter.mp he
    exact (Finset.mem_filter.mp hf).2
      ⟨z, hzf, hxv.trans (reachable_of_mem_edge heE hve hze)⟩
  · obtain ⟨e, he, hxe⟩ := mem_verts_iff_exists.mp hx
    exact ⟨e, Finset.mem_filter.mpr ⟨he, x, hxe, SimpleGraph.Reachable.refl x⟩⟩
  · obtain ⟨e, he, hye⟩ := mem_verts_iff_exists.mp hy
    refine ⟨e, Finset.mem_filter.mpr ⟨he, ?_⟩⟩
    rintro ⟨z, hze, hxz⟩
    exact hxy (hxz.trans (reachable_of_mem_edge he hze hye))

theorem ncomp_del_le {E : Finset (Finset α)} (hc : ncomp E = 1) {y : α}
    (hy : y ∈ verts E) :
    ncomp (del E {y}) ≤ (nbrs E y ∩ verts (del E {y})).card := by
  let D := del E {y}
  let mk := (adjGraph D).connectedComponentMk
  have hsub : mk '' (↑(verts D) : Set α) ⊆ mk '' (↑(nbrs E y ∩ verts D) : Set α) := by
    rintro c ⟨v, hv, rfl⟩
    obtain ⟨e, he, hve⟩ := mem_verts_iff_exists.mp hv
    have he' : e ∈ E ∧ Disjoint e ({y} : Finset α) := Finset.mem_filter.mp he
    have hne : v ≠ y := by
      intro h
      subst v
      exact (Finset.disjoint_left.mp he'.2 hve) (Finset.mem_singleton_self y)
    obtain ⟨u, hu, hvu⟩ := exists_nbr_reachable_del
      (reachable_of_ncomp_one hc (mem_verts_iff_exists.mpr ⟨e, he'.1, hve⟩) hy) hne
    have huD : u ∈ verts D := by
      obtain ⟨p⟩ := hvu.symm
      cases p with
      | nil => exact hv
      | cons h _ =>
        obtain ⟨_, f, hf, huf, _⟩ := adjGraph_adj_iff.mp h
        exact mem_verts_iff_exists.mpr ⟨f, hf, huf⟩
    exact ⟨u, Finset.mem_inter.mpr ⟨hu, huD⟩, SimpleGraph.ConnectedComponent.eq.mpr hvu.symm⟩
  have hfin := Finset.finite_toSet (nbrs E y ∩ verts D)
  calc
    ncomp (del E {y}) = (mk '' (↑(verts D) : Set α)).ncard := rfl
    _ ≤ (mk '' (↑(nbrs E y ∩ verts D) : Set α)).ncard :=
      Set.ncard_le_ncard hsub (hfin.image mk)
    _ ≤ (↑(nbrs E y ∩ verts D) : Set α).ncard := Set.ncard_image_le hfin
    _ = _ := Set.ncard_coe_finset _

theorem ncomp_del_add_lost_le {E : Finset (Finset α)} (hc : ncomp E = 1) {y : α}
    (hy : y ∈ verts E) :
    ncomp (del E {y}) + ((verts E \ verts (del E {y})).erase y).card ≤ (nbrs E y).card := by
  have hl : (verts E \ verts (del E {y})).erase y ⊆ nbrs E y \ verts (del E {y}) := by
    intro x hx
    obtain ⟨hxy, hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨hxE, hxD⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨e, he, hxe⟩ := mem_verts_iff_exists.mp hxE
    have hye : y ∈ e := by
      by_contra hny
      have hed : e ∈ del E {y} := Finset.mem_filter.mpr
        ⟨he, Finset.disjoint_left.mpr
          (fun _ hz hzy => hny (Finset.mem_singleton.mp hzy ▸ hz))⟩
      exact hxD (mem_verts_iff_exists.mpr ⟨e, hed, hxe⟩)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxy,
      Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hye⟩, hxe⟩⟩, hxD⟩
  calc
    _ ≤ (nbrs E y ∩ verts (del E {y})).card + (nbrs E y \ verts (del E {y})).card :=
      Nat.add_le_add (ncomp_del_le hc hy) (Finset.card_le_card hl)
    _ = _ := Finset.card_inter_add_card_sdiff _ _

theorem F7Free_insert_of_fresh {K : Finset (Finset α)} (hK : F7Free K)
    {e : Finset α} {w : α} (hwe : w ∈ e) (hw : w ∉ verts K) : F7Free (insert e K) := by
  intro g hg h
  obtain ⟨hA, hB, hC, hD, hF⟩ := h
  have hdiff (i : Fin 7) {a : Finset α} {j k l : Fin 7} (hi : g i ∈ a)
      (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) : a ≠ ({g j, g k, g l} : Finset α) := by
    intro heq
    rw [heq] at hi
    simp [hg.ne hij, hg.ne hik, hg.ne hil] at hi
  have h0 : g 0 ∈ verts K := mem_verts_of_two_edges hA hB
    (hdiff 1 (by simp) (by decide) (by decide) (by decide)) (by simp) (by simp)
  have h1 : g 1 ∈ verts K := mem_verts_of_two_edges hA hD
    (hdiff 0 (by simp) (by decide) (by decide) (by decide)) (by simp) (by simp)
  have h2 : g 2 ∈ verts K := mem_verts_of_two_edges hA hF
    (hdiff 0 (by simp) (by decide) (by decide) (by decide)) (by simp) (by simp)
  have h3 : g 3 ∈ verts K := mem_verts_of_two_edges hB hD
    (hdiff 0 (by simp) (by decide) (by decide) (by decide)) (by simp) (by simp)
  have h4 : g 4 ∈ verts K := mem_verts_of_two_edges hB hF
    (hdiff 0 (by simp) (by decide) (by decide) (by decide)) (by simp) (by simp)
  have h5 : g 5 ∈ verts K := mem_verts_of_two_edges hC hD
    (hdiff 0 (by simp) (by decide) (by decide) (by decide)) (by simp) (by simp)
  have h6 : g 6 ∈ verts K := mem_verts_of_two_edges hC hF
    (hdiff 0 (by simp) (by decide) (by decide) (by decide)) (by simp) (by simp)
  have keep (i j k : Fin 7) (hi : g i ∈ verts K) (hj : g j ∈ verts K)
      (hk : g k ∈ verts K) (hmem : ({g i, g j, g k} : Finset α) ∈ insert e K) :
      ({g i, g j, g k} : Finset α) ∈ K := by
    refine (Finset.mem_insert.mp hmem).resolve_left ?_
    intro heq
    have hw' : w ∈ ({g i, g j, g k} : Finset α) := heq.symm ▸ hwe
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
    rcases hw' with h | h | h
    · exact hw (h.symm ▸ hi)
    · exact hw (h.symm ▸ hj)
    · exact hw (h.symm ▸ hk)
  exact hK g hg ⟨keep 0 1 2 h0 h1 h2 hA, keep 0 3 4 h0 h3 h4 hB,
    keep 0 5 6 h0 h5 h6 hC, keep 1 3 5 h1 h3 h5 hD, keep 2 4 6 h2 h4 h6 hF⟩

theorem ncomp_insert_of_meets {K : Finset (Finset α)} (hK : ncomp K = 1)
    {f : Finset α} (hf : (f ∩ verts K).Nonempty) : ncomp (insert f K) = 1 := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨haf, haK⟩ := Finset.mem_inter.mp ha
  apply ncomp_eq_one_of_reachable (a := a)
  · rw [verts_insert]
    exact Finset.mem_union_left _ haf
  · intro z hz
    rw [verts_insert] at hz
    rcases Finset.mem_union.mp hz with hzf | hzK
    · exact reachable_of_mem_edge (Finset.mem_insert_self _ _) haf hzf
    · exact reachable_insert_of_reachable (reachable_of_ncomp_one hK haK hzK)

theorem tau_insert_fresh_ge {K : Finset (Finset α)} (hne : ∀ e ∈ K, e.Nonempty)
    {p q w : α} (hw : w ∉ verts K) (hpT : ∀ T : Finset α, IsTauSet K T → p ∉ T)
    (hqT : ∀ T : Finset α, IsTauSet K T → q ∉ T) :
    tau K + 1 ≤ tau (insert {p, q, w} K) := by
  let f : Finset α := {p, q, w}
  have hn := all_edges_nonempty_insert (f := f) ⟨p, by simp [f]⟩ hne
  obtain ⟨T, hT⟩ := tauSet_nonempty_of_edges_nonempty hn
  by_contra hsmall
  have hcard : T.card = tau (insert {p, q, w} K) := hT.2
  have hTT : IsTransversal K T := fun e he => hT.1 e (Finset.mem_insert_of_mem he)
  obtain ⟨hTK, hsub⟩ := tauSet_of_transversal_of_card_le hTT (by omega)
  obtain ⟨z, hz⟩ := hT.1 f (Finset.mem_insert_self _ _)
  obtain ⟨hzf, hzT⟩ := Finset.mem_inter.mp hz
  change z ∈ ({p, q, w} : Finset α) at hzf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzf
  rcases hzf with rfl | rfl | rfl
  · exact hpT T hTK hzT
  · exact hqT T hTK hzT
  · exact hw (hsub hzT)

theorem tau_insert_two_fresh_ge {K : Finset (Finset α)} (hne : ∀ e ∈ K, e.Nonempty)
    {v p q w w' : α} (hw : w ∉ verts K) (hw' : w' ∉ verts K)
    (hvpT : ∀ T : Finset α, IsTauSet K T → ¬ (v ∈ T ∧ p ∈ T))
    (hvqT : ∀ T : Finset α, IsTauSet K T → ¬ (v ∈ T ∧ q ∈ T)) :
    tau K + 1 ≤ tau (insert {w, v, w'} (insert {p, q, w} K)) := by
  let f : Finset α := {p, q, w}
  let f' : Finset α := {w, v, w'}
  have hn := all_edges_nonempty_insert (f := f') ⟨w, by simp [f']⟩
    (all_edges_nonempty_insert (f := f) ⟨p, by simp [f]⟩ hne)
  obtain ⟨T, hT⟩ := tauSet_nonempty_of_edges_nonempty hn
  by_contra hsmall
  have hcard : T.card = tau (insert {w, v, w'} (insert {p, q, w} K)) := hT.2
  have hTT : IsTransversal K T := fun e he =>
    hT.1 e (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he))
  obtain ⟨hTK, hsub⟩ := tauSet_of_transversal_of_card_le hTT (by omega)
  have hvT : v ∈ T := by
    obtain ⟨z, hz⟩ := hT.1 f' (Finset.mem_insert_self _ _)
    obtain ⟨hzf, hzT⟩ := Finset.mem_inter.mp hz
    change z ∈ ({w, v, w'} : Finset α) at hzf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzf
    rcases hzf with rfl | rfl | rfl
    · exact (hw (hsub hzT)).elim
    · exact hzT
    · exact (hw' (hsub hzT)).elim
  obtain ⟨z, hz⟩ := hT.1 f (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  obtain ⟨hzf, hzT⟩ := Finset.mem_inter.mp hz
  change z ∈ ({p, q, w} : Finset α) at hzf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzf
  rcases hzf with rfl | rfl | rfl
  · exact hvpT T hTK ⟨hvT, hzT⟩
  · exact hvqT T hTK ⟨hvT, hzT⟩
  · exact hw (hsub hzT)


theorem MinCounter.ncomp_eq_one {H : Finset (Finset α)} (hH : MinCounter H) :
    ncomp H = 1 := by
  classical
  have hnon : H.Nonempty := MinCounter.nonempty hH
  have hne : ∀ e ∈ H, e.Nonempty := InK.edges_nonempty hH.1
  have hpos : 1 ≤ ncomp H := one_le_ncomp hne hnon
  by_contra hnecomp
  have h2 : 2 ≤ ncomp H := by omega
  obtain ⟨E₁, E₂, hunion, hdisjE, hdisjV, hne₁, hne₂⟩ := exists_split h2
  have hE₁ : InK E₁ := InK.mono hH.1 (by rw [← hunion]; exact Finset.subset_union_left)
  have hE₂ : InK E₂ := InK.mono hH.1 (by rw [← hunion]; exact Finset.subset_union_right)
  have hcard : H.card = E₁.card + E₂.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisjE]
  have hcard₁ : 0 < E₁.card := Finset.card_pos.mpr hne₁
  have hcard₂ : 0 < E₂.card := Finset.card_pos.mpr hne₂
  have hphi₁ : 0 ≤ phi E₁ := hH.phi_nonneg_lt hE₁ (by omega)
  have hphi₂ : 0 ≤ phi E₂ := hH.phi_nonneg_lt hE₂ (by omega)
  have hphi : phi H = phi E₁ + phi E₂ := by
    rw [← hunion]
    exact phi_union_of_disjoint (InK.edges_nonempty hE₁) (InK.edges_nonempty hE₂) hdisjV
  have hgood : Good H := ⟨by omega, fun hc => by omega⟩
  exact hH.2.1 hgood

theorem MinCounter.phi_le_zero {H : Finset (Finset α)} (hH : MinCounter H) :
    phi H ≤ 0 := by
  by_contra hpos
  have h1 : 1 ≤ phi H := by omega
  exact hH.2.1 ⟨by omega, fun _ _ _ => h1⟩

theorem MinCounter.typeA_of_no_leaf {H : Finset (Finset α)} (hH : MinCounter H)
    (hnl : ¬ HasLeaf H) : phi H < 0 := by
  by_contra hnn
  have h0 : 0 ≤ phi H := by omega
  exact hH.2.1 ⟨h0, fun _ hleaf _ => (hnl hleaf).elim⟩

theorem Phi_del_add_five_le {E : Finset (Finset α)} (hE : IsL3 E) (hc : ncomp E = 1)
    {y : α} (hy : y ∈ verts E) :
    3 * (verts (del E {y})).card + 3 * (del E {y}).card + ncomp (del E {y}) + 5 ≤
      3 * (verts E).card + 3 * E.card + ncomp E := by
  classical
  have hv := card_verts_del hy
  have he := card_eq_card_del_add_deg E y
  have hn := ncomp_del_add_lost_le hc hy
  have hb := card_nbrs_le hE y
  have hd : 1 ≤ deg E y := one_le_deg hy
  omega

theorem lemma1a {H K : Finset (Finset α)} (hH : MinCounter H) (hK : InK K)
    (hKc : ncomp K = 1) (hm : K.card ≤ H.card) {y : α} (hy : y ∈ verts K)
    (hyT : ∀ T : Finset α, IsTauSet K T → y ∉ T) : 5 ≤ phi K := by
  classical
  let K' := del K {y}
  have hsub : K' ⊆ K := Finset.filter_subset _ _
  have hK' : InK K' := InK.mono hK hsub
  have hdeg : 1 ≤ deg K y := one_le_deg hy
  have hcard : K.card = K'.card + deg K y := card_eq_card_del_add_deg K y
  have hlt : K'.card < H.card := by omega
  have hnonneg : 0 ≤ phi K' := hH.phi_nonneg_lt hK' hlt
  have hne : ∀ e ∈ K, e.Nonempty := InK.edges_nonempty hK
  have htau : tau K' = tau K := tau_del_of_forced hne hyT
  have hnum := Phi_del_add_five_le hK.1 hKc hy
  unfold phi at hnonneg ⊢
  dsimp [K'] at hnonneg htau hnum ⊢
  rw [htau] at hnonneg
  omega

theorem lemma1b [Infinite α] {H K : Finset (Finset α)} (hH : MinCounter H) (hK : InK K)
    (hKc : ncomp K = 1) (hm : K.card + 2 ≤ H.card) {p q : α}
    (hp : p ∈ verts K) (hq : q ∈ verts K) (hpq : p ≠ q)
    (hnadj : ∀ e ∈ K, ¬ (p ∈ e ∧ q ∈ e))
    (hpT : ∀ T : Finset α, IsTauSet K T → p ∉ T)
    (hqT : ∀ T : Finset α, IsTauSet K T → q ∉ T) : 7 ≤ phi K := by
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset (verts K)
  obtain ⟨hL3, hnew, hu⟩ := fresh_triple_data hK.1 hp hq hpq hw hnadj
  let f : Finset α := {p, q, w}
  let L := insert f K
  have hwf : w ∈ f := by simp [f]
  have hpf : p ∈ f := by simp [f]
  have hLK : InK L := ⟨hL3, F7Free_insert_of_fresh hK.2.1 hwf hw,
    No3Reg_insert_of_fresh hK.2.2 hwf hw⟩
  have hLc : ncomp L = 1 := ncomp_insert_of_meets hKc ⟨p, Finset.mem_inter.mpr ⟨hpf, hp⟩⟩
  have hmL : L.card = K.card + 1 := Finset.card_insert_of_notMem hnew
  have hVL : verts L = insert w (verts K) := (verts_insert K f).trans hu
  have hvL : (verts L).card = (verts K).card + 1 := by
    rw [hVL, Finset.card_insert_of_notMem hw]
  have hphi := hH.phi_nonneg_lt hLK (by omega)
  have ht : tau K + 1 ≤ tau L := tau_insert_fresh_ge (all_edges_nonempty_of_l3 hK.1) hw hpT hqT
  rw [phi, hLc] at hphi
  rw [phi, hKc]
  omega

theorem lemma1c [Infinite α] {H K : Finset (Finset α)} (hH : MinCounter H) (hK : InK K)
    (hKc : ncomp K = 1) (hm : K.card + 3 ≤ H.card) {v p q : α}
    (hv : v ∈ verts K) (hp : p ∈ verts K) (hq : q ∈ verts K)
    (hvp : v ≠ p) (hvq : v ≠ q) (hpq : p ≠ q)
    (hnadj : ∀ e ∈ K, ¬ (p ∈ e ∧ q ∈ e))
    (hvpT : ∀ T : Finset α, IsTauSet K T → ¬ (v ∈ T ∧ p ∈ T))
    (hvqT : ∀ T : Finset α, IsTauSet K T → ¬ (v ∈ T ∧ q ∈ T)) : 1 ≤ phi K := by
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset (verts K)
  obtain ⟨w', hw'⟩ := Infinite.exists_notMem_finset (insert w (verts K))
  obtain ⟨hL3, hnew, hu⟩ := fresh_triple_data hK.1 hp hq hpq hw hnadj
  let f : Finset α := {p, q, w}
  let L := insert f K
  have hwf : w ∈ f := by simp [f]
  have hpf : p ∈ f := by simp [f]
  have hLK : InK L := ⟨hL3, F7Free_insert_of_fresh hK.2.1 hwf hw,
    No3Reg_insert_of_fresh hK.2.2 hwf hw⟩
  have hLc : ncomp L = 1 := ncomp_insert_of_meets hKc ⟨p, Finset.mem_inter.mpr ⟨hpf, hp⟩⟩
  have hVL : verts L = insert w (verts K) := (verts_insert K f).trans hu
  have hwL : w ∈ verts L := by rw [hVL]; exact Finset.mem_insert_self _ _
  have hvL : v ∈ verts L := by rw [hVL]; exact Finset.mem_insert_of_mem hv
  have hwfresh : w' ∉ verts L := by rw [hVL]; exact hw'
  have hwv : w ≠ v := fun h => hw (h.symm ▸ hv)
  have hvf : v ∉ f := by simp [f, hvp, hvq, hwv.symm]
  have hnL : ∀ e ∈ L, ¬ (w ∈ e ∧ v ∈ e) := by
    intro e he h
    rcases Finset.mem_insert.mp he with rfl | he
    · exact hvf h.2
    · exact hw (mem_verts_iff_exists.mpr ⟨e, he, h.1⟩)
  obtain ⟨hM3, hnew', hu'⟩ := fresh_triple_data hL3 hwL hvL hwv hwfresh hnL
  let f' : Finset α := {w, v, w'}
  let M := insert f' L
  have hw'f' : w' ∈ f' := by simp [f']
  have hwf' : w ∈ f' := by simp [f']
  have hMK : InK M := ⟨hM3, F7Free_insert_of_fresh hLK.2.1 hw'f' hwfresh,
    No3Reg_insert_of_fresh hLK.2.2 hw'f' hwfresh⟩
  have hMc : ncomp M = 1 := ncomp_insert_of_meets hLc ⟨w, Finset.mem_inter.mpr ⟨hwf', hwL⟩⟩
  have hmL : L.card = K.card + 1 := Finset.card_insert_of_notMem hnew
  have hmM : M.card = L.card + 1 := Finset.card_insert_of_notMem hnew'
  have hVM : verts M = insert w' (verts L) := (verts_insert L f').trans hu'
  have hnLcard : (verts L).card = (verts K).card + 1 := by
    rw [hVL, Finset.card_insert_of_notMem hw]
  have hnMcard : (verts M).card = (verts L).card + 1 := by
    rw [hVM, Finset.card_insert_of_notMem hwfresh]
  have hphi := hH.phi_nonneg_lt hMK (by omega)
  have ht : tau K + 1 ≤ tau M :=
    tau_insert_two_fresh_ge (all_edges_nonempty_of_l3 hK.1) hw
      (fun hx => hw' (Finset.mem_insert_of_mem hx)) hvpT hvqT
  rw [phi, hMc] at hphi
  rw [phi, hKc]
  omega

/-! ## Components, consequences (1)–(2), Lemmas 2–4, and the counting step -/

/-- The edges of `E` in the component of the vertex `v`: edges with a vertex reachable from `v`. -/
noncomputable def compOf (E : Finset (Finset α)) (v : α) : Finset (Finset α) := by
  classical exact E.filter (fun e => ∃ z ∈ e, (adjGraph E).Reachable v z)

/-- The components of `E`, as edge sets. -/
noncomputable def comps (E : Finset (Finset α)) : Finset (Finset (Finset α)) :=
  (verts E).image (compOf E)

/-- `F` is a union of components of `E`: no edge of `E` outside `F` meets a vertex of `F`
(`IsClosed` in open-problems-lab). -/
def IsClosedIn (E F : Finset (Finset α)) : Prop :=
  F ⊆ E ∧ ∀ e ∈ E, ¬ Disjoint e (verts F) → e ∈ F

/-- A light hypergraph: in `𝒜`, connected, and `φ ≤ 4`. -/
def IsLight (K : Finset (Finset α)) : Prop := InK K ∧ ncomp K = 1 ∧ phi K ≤ 4

/-- The terminals of `C` (a component of `H - x`): its vertices adjacent to `x`. -/
def terms (H C : Finset (Finset α)) (x : α) : Finset α := verts C ∩ nbrs H x

/-- The five edges of the copy of `F₇` given by `g` (the same five edges as in `F7Free`). -/
def f7edges (g : Fin 7 → α) : Finset (Finset α) :=
  {{g 0, g 1, g 2}, {g 0, g 3, g 4}, {g 0, g 5, g 6}, {g 1, g 3, g 5}, {g 2, g 4, g 6}}

/-- Every vertex set `S` with at least two vertices spans at most `|S| - 2` edges (the sparsity of
progression hypergraphs of `(4,5)`-sets, `apEdges_sparse` in open-problems-lab). -/
def Sparse (E : Finset (Finset α)) : Prop :=
  ∀ S : Finset α, 2 ≤ S.card → (E.filter (· ⊆ S)).card + 2 ≤ S.card

theorem exists_reach_of_sep {E F : Finset (Finset α)} {S : Finset α}
    (hsep : ∀ g ∈ E, ∀ u ∈ g, u ∈ verts F → u ∉ S → g ∈ F) {w z : α}
    (hw : w ∈ verts F) (hz : z ∈ S) (hwz : (adjGraph E).Reachable w z) :
    ∃ s ∈ S, s ∈ verts F ∧ (adjGraph F).Reachable w s := by
  obtain ⟨walk⟩ := hwz
  induction walk with
  | nil => exact ⟨_, hz, hw, SimpleGraph.Reachable.refl _⟩
  | @cons a b c hab _ ih =>
    by_cases haS : a ∈ S
    · exact ⟨a, haS, hw, SimpleGraph.Reachable.refl a⟩
    · obtain ⟨hab', e, he, ha, hb⟩ := adjGraph_adj_iff.mp hab
      have heF : e ∈ F := hsep e he a ha hw haS
      have hbF : b ∈ verts F := mem_verts_iff_exists.mpr ⟨e, heF, hb⟩
      obtain ⟨s, hs, hsF, hbs⟩ := ih hbF hz
      exact ⟨s, hs, hsF, (adjGraph_adj_iff.mpr ⟨hab', e, heF, ha, hb⟩).reachable.trans hbs⟩

theorem ncomp_le_of_sep {E F : Finset (Finset α)} {S : Finset α} (hFE : F ⊆ E)
    (hsep : ∀ g ∈ E, ∀ u ∈ g, u ∈ verts F → u ∉ S → g ∈ F) (hc : ncomp E = 1)
    {z : α} (hz : z ∈ S) (hzE : z ∈ verts E) :
    ncomp F ≤ (S ∩ verts F).card := by
  let mk := (adjGraph F).connectedComponentMk
  have hsub : mk '' (↑(verts F) : Set α) ⊆ mk '' (↑(S ∩ verts F) : Set α) := by
    rintro c ⟨v, hv, rfl⟩
    have hvF : v ∈ verts F := hv
    obtain ⟨e, he, hve⟩ := mem_verts_iff_exists.mp hvF
    have hvE : v ∈ verts E := mem_verts_iff_exists.mpr ⟨e, hFE he, hve⟩
    obtain ⟨s, hs, hsF, hvs⟩ :=
      exists_reach_of_sep hsep hvF hz (reachable_of_ncomp_one hc hvE hzE)
    exact ⟨s, Finset.mem_inter.mpr ⟨hs, hsF⟩, SimpleGraph.ConnectedComponent.eq.mpr hvs.symm⟩
  have hfin := Finset.finite_toSet (S ∩ verts F)
  calc
    ncomp F = (mk '' (↑(verts F) : Set α)).ncard := rfl
    _ ≤ (mk '' (↑(S ∩ verts F) : Set α)).ncard :=
      Set.ncard_le_ncard hsub (hfin.image mk)
    _ ≤ (↑(S ∩ verts F) : Set α).ncard := Set.ncard_image_le hfin
    _ = _ := Set.ncard_coe_finset _

theorem ncomp_erase_le {E : Finset (Finset α)} (hc : ncomp E = 1) {f : Finset α}
    (hf : f ∈ E) (hfne : f.Nonempty) :
    ncomp (E.erase f) ≤ (f ∩ verts (E.erase f)).card := by
  obtain ⟨z, hz⟩ := hfne
  refine ncomp_le_of_sep (Finset.erase_subset f E) ?_ hc hz (mem_verts_of_mem hf hz)
  intro g hg u hug _ huf
  exact Finset.mem_erase.mpr ⟨fun hgf => huf (hgf ▸ hug), hg⟩

theorem card_verts_erase {E : Finset (Finset α)} {f : Finset α} (hf : f ∈ E) :
    (verts E).card = (verts (E.erase f)).card + (f \ verts (E.erase f)).card := by
  classical
  have hE : insert f (E.erase f) = E := Finset.insert_erase hf
  rw [← hE, verts_insert]
  let V := verts (E.erase f)
  have hunion : f ∪ V = V ∪ (f \ V) := by
    ext x
    by_cases hx : x ∈ V <;> simp [hx]
  rw [hunion, Finset.card_union_of_disjoint]
  · simp [V]
  · apply Finset.disjoint_left.mpr
    intro x hxV hxf
    exact (Finset.mem_sdiff.mp hxf).2 hxV


theorem IsLight.exists_tauSet_mem {H K : Finset (Finset α)} (hH : MinCounter H)
    (hK : IsLight K) (hm : K.card ≤ H.card) {y : α} (hy : y ∈ verts K) :
    ∃ T : Finset α, IsTauSet K T ∧ y ∈ T := by
  by_contra h
  simp only [not_exists, not_and] at h
  have hlow : 5 ≤ phi K := lemma1a hH hK.1 hK.2.1 hm hy h
  have hupper : phi K ≤ 4 := hK.2.2
  omega

theorem IsLight.tau_del {H G : Finset (Finset α)} (hH : MinCounter H)
    (hG : IsLight G) (hm : G.card ≤ H.card) {y : α} (hy : y ∈ verts G) :
    tau (del G {y}) + 1 = tau G := by
  have hne := InK.edges_nonempty hG.1
  have hle := tau_le_tau_del_add_one hne y
  obtain ⟨T, hT, hyT⟩ := IsLight.exists_tauSet_mem hH hG hm hy
  have htrans : IsTransversal (del G {y}) (T.erase y) := by
    intro e he
    have heG : e ∈ G := (Finset.mem_filter.mp he).1
    have hedge : Disjoint e ({y} : Finset α) := (Finset.mem_filter.mp he).2
    obtain ⟨x, hx⟩ := hT.1 e heG
    obtain ⟨hxe, hxT⟩ := Finset.mem_inter.mp hx
    refine ⟨x, Finset.mem_inter.mpr ⟨hxe, Finset.mem_erase.mpr ⟨?_, hxT⟩⟩⟩
    rintro rfl
    exact (Finset.disjoint_left.mp hedge) hxe (Finset.mem_singleton_self _)
  have hcard : (T.erase y).card = T.card - 1 := Finset.card_erase_of_mem hyT
  have hlow : tau (del G {y}) ≤ (T.erase y).card := tau_le_card htrans
  have hTcardpos : 1 ≤ T.card := Finset.one_le_card.mpr ⟨y, hyT⟩
  have := hT.2
  omega

theorem MinCounter.isLight {H : Finset (Finset α)} (hH : MinCounter H) : IsLight H :=
  ⟨hH.1, hH.ncomp_eq_one, by have := hH.phi_le_zero; omega⟩

theorem MinCounter.exists_tauSet_mem {H : Finset (Finset α)} (hH : MinCounter H) {y : α}
    (hy : y ∈ verts H) : ∃ T : Finset α, IsTauSet H T ∧ y ∈ T :=
  hH.isLight.exists_tauSet_mem hH le_rfl hy

theorem MinCounter.tau_del {H : Finset (Finset α)} (hH : MinCounter H) {y : α}
    (hy : y ∈ verts H) : tau (del H {y}) + 1 = tau H :=
  hH.isLight.tau_del hH le_rfl hy

theorem IsLight.exists_transversal_superset {H K : Finset (Finset α)} (hH : MinCounter H)
    (hK : IsLight K) (hm : K.card ≤ H.card) {S : Finset α} (hS : S ⊆ verts K)
    (hSne : S.Nonempty) :
    ∃ T : Finset α, IsTransversal K T ∧ S ⊆ T ∧ T.card + 1 ≤ tau K + S.card := by
  obtain ⟨y, hyS⟩ := hSne
  have hyK : y ∈ verts K := hS hyS
  obtain ⟨T₀, hT₀, hyT₀⟩ := IsLight.exists_tauSet_mem hH hK hm hyK
  refine ⟨T₀ ∪ S, ?_, fun x hx => Finset.mem_union_right _ hx, ?_⟩
  · intro e he
    obtain ⟨x, hx⟩ := hT₀.1 e he
    obtain ⟨hxe, hxT₀⟩ := Finset.mem_inter.mp hx
    exact ⟨x, Finset.mem_inter.mpr ⟨hxe, Finset.mem_union_left _ hxT₀⟩⟩
  · have hpos : 1 ≤ (T₀ ∩ S).card := Finset.one_le_card.mpr ⟨y, Finset.mem_inter.mpr ⟨hyT₀, hyS⟩⟩
    have hcard := Finset.card_union_add_card_inter T₀ S
    rw [hT₀.2] at hcard
    omega

theorem tau_erase_of_phi_le_zero {H G : Finset (Finset α)} (hH : MinCounter H)
    (hG : InK G) (hGc : ncomp G = 1) (hm : G.card ≤ H.card) (hphi : phi G ≤ 0)
    {f : Finset α} (hf : f ∈ G) : tau (G.erase f) + 1 = tau G := by
  have hne := InK.edges_nonempty hG
  have hneE : ∀ e ∈ G.erase f, e.Nonempty := fun e he => hne e (Finset.mem_of_mem_erase he)
  have hf3 : f.card = 3 := hG.1.card3 f hf
  have hmono : tau (G.erase f) ≤ tau G := tau_mono hne (Finset.erase_subset f G)
  have hup : tau G ≤ tau (G.erase f) + 1 := by
    obtain ⟨T, hT, -⟩ := exists_tauSet hneE
    obtain ⟨a, ha⟩ := hne f hf
    have htr : IsTransversal G (insert a T) := by
      intro e he
      by_cases hef : e = f
      · rw [hef]; exact ⟨a, Finset.mem_inter.mpr ⟨ha, Finset.mem_insert_self a T⟩⟩
      · obtain ⟨b, hb⟩ := hT.1 e (Finset.mem_erase.mpr ⟨hef, he⟩)
        rw [Finset.mem_inter] at hb
        exact ⟨b, Finset.mem_inter.mpr ⟨hb.1, Finset.mem_insert_of_mem hb.2⟩⟩
    calc tau G ≤ (insert a T).card := tau_le_card htr
      _ ≤ T.card + 1 := Finset.card_insert_le a T
      _ = tau (G.erase f) + 1 := by rw [hT.2]
  by_contra hne1
  have heq : tau (G.erase f) = tau G := by omega
  have hlt : (G.erase f).card < H.card := lt_of_lt_of_le (Finset.card_erase_lt_of_mem hf) hm
  have h0 : 0 ≤ phi (G.erase f) := hH.phi_nonneg_lt (InK.mono hG (Finset.erase_subset f G)) hlt
  have hcv := card_verts_erase hf
  have hmE : (G.erase f).card + 1 = G.card := Finset.card_erase_add_one hf
  have hce := ncomp_erase_le hGc hf (hne f hf)
  have hsplit := Finset.card_inter_add_card_sdiff f (verts (G.erase f))
  unfold phi at h0 hphi
  rw [heq] at h0
  omega

theorem MinCounter.tau_erase {H : Finset (Finset α)} (hH : MinCounter H) {f : Finset α}
    (hf : f ∈ H) : tau (H.erase f) + 1 = tau H :=
  tau_erase_of_phi_le_zero hH hH.1 hH.ncomp_eq_one le_rfl hH.phi_le_zero hf

/-- Super-Lemma 3 arithmetic core: `φ(A) + φ(B) + 1 ≤ φ(G)`! -/
theorem phi_add_phi_add_one_le {G A B : Finset (Finset α)} {e : Finset α}
    (hne : ∀ g ∈ G, g.Nonempty) (hA : A ⊆ G) (hB : B ⊆ G) (he : e ∈ G) (heA : e ∉ A)
    (heB : e ∉ B) (hdisj : Disjoint (verts A) (verts B)) (hcG : ncomp G = 1)
    (hcA : ncomp A = 1) (hcB : ncomp B ≤ 2) (htau : tau G ≤ tau A + tau B) :
    phi A + phi B + 1 ≤ phi G := by
  classical
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro g hgA hgB
    obtain ⟨x, hx⟩ := hne g (hA hgA)
    exact Finset.disjoint_left.mp hdisj (mem_verts_of_mem hgA hx) (mem_verts_of_mem hgB hx)
  have heAB : e ∉ A ∪ B := by simp [heA, heB]
  have hsubAB : A ∪ B ⊆ G := Finset.union_subset hA hB
  have hcardE : A.card + B.card + 1 ≤ G.card := by
    have hsub : insert e (A ∪ B) ⊆ G := by
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hgAB
      · exact he
      · exact hsubAB hgAB
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem heAB, Finset.card_union_of_disjoint hAB] at hcard
    omega
  have hverts' : verts A ∪ verts B ⊆ verts G := by
    rw [← verts_union]
    intro x hx
    obtain ⟨g, hg, hxg⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨g, hsubAB hg, hxg⟩
  have hcardV : (verts A).card + (verts B).card ≤ (verts G).card := by
    have hcard := Finset.card_le_card hverts'
    rwa [Finset.card_union_of_disjoint hdisj] at hcard
  unfold phi
  omega

omit [DecidableEq α] in
theorem mem_compOf {E : Finset (Finset α)} {v : α} {e : Finset α} :
    e ∈ compOf E v ↔ e ∈ E ∧ ∃ z ∈ e, (adjGraph E).Reachable v z := by
  classical
  unfold compOf
  exact Finset.mem_filter

theorem isClosedIn_compOf (E : Finset (Finset α)) (v : α) : IsClosedIn E (compOf E v) := by
  refine ⟨fun e he => (mem_compOf.mp he).1, ?_⟩
  intro e he hmeet
  obtain ⟨w, hwe, hwC⟩ := Finset.not_disjoint_iff.mp hmeet
  obtain ⟨g, hg, hwg⟩ := mem_verts_iff_exists.mp hwC
  obtain ⟨hgE, z, hzg, hvz⟩ := mem_compOf.mp hg
  exact mem_compOf.mpr ⟨he, w, hwe, hvz.trans (reachable_of_mem_edge hgE hzg hwg)⟩

theorem phi_eq_of_isClosedIn {E F : Finset (Finset α)} (hne : ∀ e ∈ E, e.Nonempty)
    (hF : IsClosedIn E F) : phi E = phi F + phi (E \ F) := by
  have hdisj : Disjoint (verts F) (verts (E \ F)) := by
    rw [Finset.disjoint_left]
    intro w hwF hwD
    obtain ⟨g, hg, hwg⟩ := mem_verts_iff_exists.mp hwD
    have hg' := Finset.mem_sdiff.mp hg
    exact hg'.2 (hF.2 g hg'.1 (Finset.not_disjoint_iff.mpr ⟨w, hwg, hwF⟩))
  have h := phi_union_of_disjoint (fun e he => hne e (hF.1 he))
    (fun e he => hne e (Finset.mem_sdiff.mp he).1) hdisj
  rw [Finset.union_sdiff_of_subset hF.1] at h
  exact h

theorem mem_verts_compOf {E : Finset (Finset α)} {v : α} (hv : v ∈ verts E) :
    v ∈ verts (compOf E v) := by
  obtain ⟨e, he, hve⟩ := mem_verts_iff_exists.mp hv
  exact mem_verts_iff_exists.mpr
    ⟨e, mem_compOf.mpr ⟨he, v, hve, SimpleGraph.Reachable.refl v⟩, hve⟩

theorem compOf_eq_compOf_iff {E : Finset (Finset α)} {u v : α} (hu : u ∈ verts E)
    (hv : v ∈ verts E) : compOf E u = compOf E v ↔ (adjGraph E).Reachable u v := by
  have _hv : v ∈ verts E := hv
  constructor
  · intro h
    have hu' : u ∈ verts (compOf E v) := h ▸ mem_verts_compOf hu
    obtain ⟨g, hg, hug⟩ := mem_verts_iff_exists.mp hu'
    obtain ⟨hgE, z, hzg, hvz⟩ := mem_compOf.mp hg
    exact (hvz.trans (reachable_of_mem_edge hgE hzg hug)).symm
  · intro h
    ext e
    simp only [mem_compOf]
    constructor
    · rintro ⟨he, z, hz, huz⟩
      exact ⟨he, z, hz, h.symm.trans huz⟩
    · rintro ⟨he, z, hz, hvz⟩
      exact ⟨he, z, hz, h.trans hvz⟩

theorem ncomp_compOf {E : Finset (Finset α)} {v : α} (hv : v ∈ verts E) :
    ncomp (compOf E v) = 1 := by
  apply ncomp_eq_one_of_reachable (mem_verts_compOf hv)
  intro w hw
  obtain ⟨g, hg, hwg⟩ := mem_verts_iff_exists.mp hw
  obtain ⟨hgE, z, hzg, hvz⟩ := mem_compOf.mp hg
  have hvw : (adjGraph E).Reachable v w := hvz.trans (reachable_of_mem_edge hgE hzg hwg)
  have hsep : ∀ g ∈ E, ∀ u ∈ g, u ∈ verts (compOf E v) → u ∉ ({v} : Finset α) →
      g ∈ compOf E v := by
    intro g' hg' u hug' hu _
    obtain ⟨g'', hg'', hug''⟩ := mem_verts_iff_exists.mp hu
    obtain ⟨hg''E, z', hz', hvz'⟩ := mem_compOf.mp hg''
    exact mem_compOf.mpr ⟨hg', u, hug', hvz'.trans (reachable_of_mem_edge hg''E hz' hug'')⟩
  obtain ⟨s, hs, -, hws⟩ :=
    exists_reach_of_sep hsep hw (Finset.mem_singleton_self v) hvw.symm
  rw [Finset.mem_singleton] at hs
  rw [hs] at hws
  exact hws.symm

theorem phi_biUnion (P : Finset (Finset (Finset α)))
    (hne : ∀ C ∈ P, ∀ e ∈ C, e.Nonempty)
    (hdisj : (P : Set (Finset (Finset α))).PairwiseDisjoint verts) :
    phi (P.biUnion id) = ∑ C ∈ P, phi C := by
  induction P using Finset.induction_on with
  | empty => simp [phi_empty]
  | @insert C P hCP ih =>
    have hneP : ∀ C' ∈ P, ∀ e ∈ C', e.Nonempty :=
      fun C' hC' => hne C' (Finset.mem_insert_of_mem hC')
    have hdisjP : (P : Set (Finset (Finset α))).PairwiseDisjoint verts :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert C P))
    have hneU : ∀ e ∈ P.biUnion id, e.Nonempty := by
      intro e he
      obtain ⟨C', hC', heC'⟩ := Finset.mem_biUnion.mp he
      exact hneP C' hC' e heC'
    have hCd : Disjoint (verts C) (verts (P.biUnion id)) := by
      rw [Finset.disjoint_left]
      intro w hwC hwP
      obtain ⟨e, he, hwe⟩ := mem_verts_iff_exists.mp hwP
      obtain ⟨C', hC', heC'⟩ := Finset.mem_biUnion.mp he
      have hne' : C ≠ C' := fun h => hCP (h ▸ hC')
      have hd := hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self C P))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hC')) hne'
      exact Finset.disjoint_left.mp hd hwC (mem_verts_of_mem heC' hwe)
    rw [Finset.biUnion_insert, id_eq, Finset.sum_insert hCP,
      phi_union_of_disjoint (hne C (Finset.mem_insert_self C P)) hneU hCd, ih hneP hdisjP]

theorem biUnion_comps {E : Finset (Finset α)} (hne : ∀ e ∈ E, e.Nonempty) :
    (comps E).biUnion id = E := by
  ext e
  simp only [Finset.mem_biUnion, id]
  constructor
  · rintro ⟨C, hC, heC⟩
    unfold comps at hC
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hC
    exact (mem_compOf.mp heC).1
  · intro he
    obtain ⟨v, hv⟩ := hne e he
    refine ⟨compOf E v, ?_, mem_compOf.mpr ⟨he, v, hv, SimpleGraph.Reachable.refl v⟩⟩
    unfold comps
    exact Finset.mem_image_of_mem _ (mem_verts_iff_exists.mpr ⟨e, he, hv⟩)

theorem comps_pairwiseDisjoint (E : Finset (Finset α)) :
    (comps E : Set (Finset (Finset α))).PairwiseDisjoint verts := by
  intro C₁ h₁ C₂ h₂ hne
  rw [Finset.mem_coe] at h₁ h₂
  unfold comps at h₁ h₂
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h₁
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h₂
  show Disjoint (verts (compOf E u)) (verts (compOf E v))
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  apply hne
  rw [compOf_eq_compOf_iff hu hv]
  obtain ⟨g₁, hg₁, hwg₁⟩ := mem_verts_iff_exists.mp hw₁
  obtain ⟨hg₁E, z₁, hz₁, huz₁⟩ := mem_compOf.mp hg₁
  obtain ⟨g₂, hg₂, hwg₂⟩ := mem_verts_iff_exists.mp hw₂
  obtain ⟨hg₂E, z₂, hz₂, hvz₂⟩ := mem_compOf.mp hg₂
  exact (huz₁.trans (reachable_of_mem_edge hg₁E hz₁ hwg₁)).trans
    (hvz₂.trans (reachable_of_mem_edge hg₂E hz₂ hwg₂)).symm

theorem phi_eq_sum_comps {E : Finset (Finset α)} (hne : ∀ e ∈ E, e.Nonempty) :
    phi E = ∑ C ∈ comps E, phi C := by
  have hneC : ∀ C ∈ comps E, ∀ e ∈ C, e.Nonempty := by
    intro C hC e he
    unfold comps at hC
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hC
    exact hne e (mem_compOf.mp he).1
  have h := phi_biUnion (comps E) hneC (comps_pairwiseDisjoint E)
  rw [biUnion_comps hne] at h
  exact h

theorem ncomp_eq_card_comps (E : Finset (Finset α)) : ncomp E = (comps E).card := by
  classical
  have hkey : ∀ u ∈ verts E, ∀ v ∈ verts E,
      ((adjGraph E).connectedComponentMk u = (adjGraph E).connectedComponentMk v ↔
        compOf E u = compOf E v) := by
    intro u hu v hv
    rw [compOf_eq_compOf_iff hu hv, SimpleGraph.ConnectedComponent.eq]
  have h1 : ncomp E = ((verts E).image (adjGraph E).connectedComponentMk).card := by
    unfold ncomp
    rw [← Finset.coe_image, Set.ncard_coe_finset]
  have hfst : ((verts E).image
      (fun v => ((adjGraph E).connectedComponentMk v, compOf E v))).image Prod.fst =
      (verts E).image (adjGraph E).connectedComponentMk := by
    simp [Finset.image_image, Function.comp_def]
  have hsnd : ((verts E).image
      (fun v => ((adjGraph E).connectedComponentMk v, compOf E v))).image Prod.snd =
      (verts E).image (compOf E) := by
    simp [Finset.image_image, Function.comp_def]
  have injfst : Set.InjOn Prod.fst
      (↑((verts E).image
        (fun v => ((adjGraph E).connectedComponentMk v, compOf E v))) :
        Set ((adjGraph E).ConnectedComponent × Finset (Finset α))) := by
    intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_image] at hp hq
    obtain ⟨u, hu, rfl⟩ := hp
    obtain ⟨v, hv, rfl⟩ := hq
    exact Prod.ext hpq ((hkey u hu v hv).mp hpq)
  have injsnd : Set.InjOn Prod.snd
      (↑((verts E).image
        (fun v => ((adjGraph E).connectedComponentMk v, compOf E v))) :
        Set ((adjGraph E).ConnectedComponent × Finset (Finset α))) := by
    intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_image] at hp hq
    obtain ⟨u, hu, rfl⟩ := hp
    obtain ⟨v, hv, rfl⟩ := hq
    exact Prod.ext ((hkey u hu v hv).mpr hpq) hpq
  rw [h1, comps, ← hfst, ← hsnd, Finset.card_image_of_injOn injfst,
    Finset.card_image_of_injOn injsnd]

theorem mem_comps {E C : Finset (Finset α)} :
    C ∈ comps E ↔ ∃ v ∈ verts E, compOf E v = C := by
  unfold comps
  exact Finset.mem_image

theorem isClosedIn_of_mem_comps {E C : Finset (Finset α)} (hC : C ∈ comps E) :
    IsClosedIn E C := by
  obtain ⟨v, -, rfl⟩ := mem_comps.mp hC
  exact isClosedIn_compOf E v

theorem ncomp_of_mem_comps {E C : Finset (Finset α)} (hC : C ∈ comps E) : ncomp C = 1 := by
  obtain ⟨v, hv, rfl⟩ := mem_comps.mp hC
  exact ncomp_compOf hv

theorem nonempty_of_mem_comps {E C : Finset (Finset α)} (hC : C ∈ comps E) : C.Nonempty := by
  obtain ⟨v, hv, rfl⟩ := mem_comps.mp hC
  obtain ⟨g, hg, -⟩ := mem_verts_iff_exists.mp (mem_verts_compOf hv)
  exact ⟨g, hg⟩

theorem tau_empty : tau (∅ : Finset (Finset α)) = 0 := by
  have h := tau_le_card (E := (∅ : Finset (Finset α))) (T := ∅) (fun e he => by simp at he)
  simpa using h

theorem tau_biUnion (P : Finset (Finset (Finset α)))
    (hne : ∀ C ∈ P, ∀ e ∈ C, e.Nonempty)
    (hdisj : (P : Set (Finset (Finset α))).PairwiseDisjoint verts) :
    tau (P.biUnion id) = ∑ C ∈ P, tau C := by
  induction P using Finset.induction_on with
  | empty => simp [tau_empty]
  | @insert C P hCP ih =>
    have hneP : ∀ C' ∈ P, ∀ e ∈ C', e.Nonempty :=
      fun C' hC' => hne C' (Finset.mem_insert_of_mem hC')
    have hdisjP : (P : Set (Finset (Finset α))).PairwiseDisjoint verts :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert C P))
    have hneU : ∀ e ∈ P.biUnion id, e.Nonempty := by
      intro e he
      obtain ⟨C', hC', heC'⟩ := Finset.mem_biUnion.mp he
      exact hneP C' hC' e heC'
    have hCd : Disjoint (verts C) (verts (P.biUnion id)) := by
      rw [Finset.disjoint_left]
      intro w hwC hwP
      obtain ⟨e, he, hwe⟩ := mem_verts_iff_exists.mp hwP
      obtain ⟨C', hC', heC'⟩ := Finset.mem_biUnion.mp he
      have hne' : C ≠ C' := fun h => hCP (h ▸ hC')
      have hd := hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self C P))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hC')) hne'
      exact Finset.disjoint_left.mp hd hwC (mem_verts_of_mem heC' hwe)
    rw [Finset.biUnion_insert, id_eq, Finset.sum_insert hCP,
      tau_union_of_disjoint (hne C (Finset.mem_insert_self C P)) hneU hCd, ih hneP hdisjP]

theorem tau_eq_sum_comps {E : Finset (Finset α)} (hne : ∀ e ∈ E, e.Nonempty) :
    tau E = ∑ C ∈ comps E, tau C := by
  have hneC : ∀ C ∈ comps E, ∀ e ∈ C, e.Nonempty := by
    intro C hC e he
    unfold comps at hC
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hC
    exact hne e (mem_compOf.mp he).1
  have h := tau_biUnion (comps E) hneC (comps_pairwiseDisjoint E)
  rw [biUnion_comps hne] at h
  exact h

theorem one_le_tau {E : Finset (Finset α)} (hne : ∀ e ∈ E, e.Nonempty) (hE : E.Nonempty) :
    1 ≤ tau E := by
  obtain ⟨T, hT, -⟩ := exists_tauSet hne
  obtain ⟨e, he⟩ := hE
  obtain ⟨v, hv⟩ := hT.1 e he
  rw [← hT.2]
  exact Finset.card_pos.mpr ⟨v, (Finset.mem_inter.mp hv).2⟩


theorem lemma2_sum_of_light {H G : Finset (Finset α)} (hH : MinCounter H)
    (hG : IsLight G) (hm : G.card ≤ H.card) {x : α} (hx : x ∈ verts G) :
    (∑ C ∈ comps (del G {x}), phi C) +
        3 * (((verts G \ verts (del G {x})).erase x).card : ℤ) + 3 * (deg G x : ℤ) =
      phi G + 9 + ((comps (del G {x})).card : ℤ) := by
  have hne := InK.edges_nonempty hG.1
  have hneD : ∀ e ∈ del G {x}, e.Nonempty := fun e he => hne e (Finset.mem_filter.mp he).1
  rw [← phi_eq_sum_comps hneD, ← ncomp_eq_card_comps]
  have hv : ((verts G).card : ℤ) = (verts (del G {x})).card + 1 +
      ((verts G \ verts (del G {x})).erase x).card := by exact_mod_cast card_verts_del hx
  have hmE : (G.card : ℤ) = (del G {x}).card + deg G x := by
    exact_mod_cast card_eq_card_del_add_deg G x
  have ht : (tau G : ℤ) = tau (del G {x}) + 1 := by exact_mod_cast (hG.tau_del hH hm hx).symm
  have hc : (ncomp G : ℤ) = 1 := by exact_mod_cast hG.2.1
  unfold phi
  linarith

theorem lemma2_sum {H : Finset (Finset α)} (hH : MinCounter H) {x : α} (hx : x ∈ verts H) :
    (∑ C ∈ comps (del H {x}), phi C) +
        3 * (((verts H \ verts (del H {x})).erase x).card : ℤ) + 3 * (deg H x : ℤ) =
      phi H + 9 + ((comps (del H {x})).card : ℤ) :=
  lemma2_sum_of_light hH hH.isLight le_rfl hx

theorem lemma2_count_of_conn {G : Finset (Finset α)} (hL : IsL3 G) (hc : ncomp G = 1)
    {x : α} (hx : x ∈ verts G) :
    (comps (del G {x})).card + ((verts G \ verts (del G {x})).erase x).card ≤ 2 * deg G x := by
  rw [← ncomp_eq_card_comps]
  have h1 := ncomp_del_add_lost_le hc hx
  have h2 := card_nbrs_le hL x
  omega

theorem lemma2_count {H : Finset (Finset α)} (hH : MinCounter H) {x : α}
    (hx : x ∈ verts H) :
    (comps (del H {x})).card + ((verts H \ verts (del H {x})).erase x).card ≤ 2 * deg H x :=
  lemma2_count_of_conn hH.1.1 hH.ncomp_eq_one hx

/-- **Super-Lemma 3 (`no_light_bridge`)**: In any connected `G ∈ 𝒦` with `|G| ≤ |H|` and `φ(G) ≤ 0`,
no single edge `e ∈ G` can separate a light connected subhypergraph `C ⊂ G` from `(G.erase e) \ C`. -/
theorem no_light_bridge {H G C : Finset (Finset α)} (hH : MinCounter H)
    (hG : InK G) (hGc : ncomp G = 1) (hm : G.card ≤ H.card) (hGphi : phi G ≤ 0)
    (hCG : C ⊆ G) (hCc : ncomp C = 1) (hCl : phi C ≤ 4)
    {e : Finset α} (he : e ∈ G) (heC : e ∉ C) (hmeet : ¬ Disjoint e (verts C))
    (honly : ∀ g ∈ G, ¬ Disjoint g (verts C) → g ∈ C ∨ g = e) : False := by
  have hne := InK.edges_nonempty hG
  obtain ⟨p, hpe, hpC⟩ := Finset.not_disjoint_iff.mp hmeet
  let G₂ := (G.erase e) \ C
  have hG₂G : G₂ ⊆ G := fun g hg => Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hg).1
  have heG₂ : e ∉ G₂ := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  have hdisj : Disjoint (verts C) (verts G₂) := by
    rw [Finset.disjoint_left]
    intro u huC huG₂
    obtain ⟨g, hg, hug⟩ := mem_verts_iff_exists.mp huG₂
    have hg' := Finset.mem_sdiff.mp hg
    have hg'' := Finset.mem_erase.mp hg'.1
    rcases honly g hg''.2 (Finset.not_disjoint_iff.mpr ⟨u, hug, huC⟩) with h | h
    · exact hg'.2 h
    · exact hg''.1 h
  have hsep : ∀ g ∈ G, ∀ u ∈ g, u ∈ verts G₂ → u ∉ e → g ∈ G₂ := by
    intro g hg u hug huG₂ hue
    have hge : g ≠ e := fun h => hue (h ▸ hug)
    have hgC : g ∉ C := fun h =>
      Finset.disjoint_left.mp hdisj (mem_verts_iff_exists.mpr ⟨g, h, hug⟩) huG₂
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hge, hg⟩, hgC⟩
  have hcB : ncomp G₂ ≤ 2 := by
    have h1 := ncomp_le_of_sep hG₂G hsep hGc hpe (mem_verts_of_mem he hpe)
    have h2 : e ∩ verts G₂ ⊆ e.erase p := by
      intro u hu
      rw [Finset.mem_inter] at hu
      refine Finset.mem_erase.mpr ⟨?_, hu.1⟩
      rintro rfl
      exact Finset.disjoint_left.mp hdisj hpC hu.2
    have h3 := Finset.card_le_card h2
    rw [Finset.card_erase_of_mem hpe, hG.1.card3 e he] at h3
    omega
  have hCK : InK C := InK.mono hG hCG
  have hCL : IsLight C := ⟨hCK, hCc, hCl⟩
  have hltC : C.card < G.card := Finset.card_lt_card ⟨hCG, fun h => heC (h he)⟩
  have hltB : G₂.card < G.card := Finset.card_lt_card ⟨hG₂G, fun h => heG₂ (h he)⟩
  obtain ⟨TC, hTC, hpTC⟩ := IsLight.exists_tauSet_mem hH hCL (le_of_lt (lt_of_lt_of_le hltC hm)) hpC
  obtain ⟨T₂, hT₂, -⟩ := exists_tauSet (fun g hg => hne g (hG₂G hg))
  have htr : IsTransversal G (TC ∪ T₂) := by
    intro g hg
    by_cases hgC : g ∈ C
    · obtain ⟨u, hu⟩ := hTC.1 g hgC
      obtain ⟨hug, huT⟩ := Finset.mem_inter.mp hu
      exact ⟨u, Finset.mem_inter.mpr ⟨hug, Finset.mem_union_left _ huT⟩⟩
    · by_cases hge : g = e
      · rw [hge]; exact ⟨p, Finset.mem_inter.mpr ⟨hpe, Finset.mem_union_left _ hpTC⟩⟩
      · have hgG₂ : g ∈ G₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hge, hg⟩, hgC⟩
        obtain ⟨u, hu⟩ := hT₂.1 g hgG₂
        obtain ⟨hug, huT⟩ := Finset.mem_inter.mp hu
        exact ⟨u, Finset.mem_inter.mpr ⟨hug, Finset.mem_union_right _ huT⟩⟩
  have htau : tau G ≤ tau C + tau G₂ := by
    calc tau G ≤ (TC ∪ T₂).card := tau_le_card htr
      _ ≤ TC.card + T₂.card := Finset.card_union_le TC T₂
      _ = tau C + tau G₂ := by rw [hTC.2, hT₂.2]
  have hle := phi_add_phi_add_one_le hne hCG hG₂G he heC heG₂ hdisj hGc hCc hcB htau
  have h1 := hH.phi_nonneg_lt hCK (lt_of_lt_of_le hltC hm)
  have h2 := hH.phi_nonneg_lt (InK.mono hG hG₂G) (lt_of_lt_of_le hltB hm)
  omega

/-- **Cut-Vertex Lemma (`no_light_cut_vertex`)**: In any connected `G ∈ 𝒦` with `|G| ≤ |H|`
and `φ(G) ≤ 0`, no nonempty proper light connected subhypergraph `C ⊂ G` can attach to `G \ C`
at a single vertex `w`. -/
theorem no_light_cut_vertex {H G C : Finset (Finset α)} (hH : MinCounter H)
    (hG : InK G) (hGc : ncomp G = 1) (hm : G.card ≤ H.card) (hGphi : phi G ≤ 0)
    (hCG : C ⊆ G) (hCne : C.Nonempty) (hCc : ncomp C = 1) (hCl : phi C ≤ 4)
    {w : α} (hwC : w ∈ verts C)
    (hcut : ∀ g ∈ G \ C, ∀ u ∈ g, u ∈ verts C → u = w)
    (hGout : (G \ C).Nonempty) : False := by
  have hne := InK.edges_nonempty hG
  let R := G \ C
  have hRG : R ⊆ G := Finset.sdiff_subset
  have hCR_disj : Disjoint C R := Finset.disjoint_sdiff
  have hwR : w ∈ verts R := by
    obtain ⟨g₀, hg₀R⟩ := hGout
    obtain ⟨x₀, hx₀g₀⟩ := hne g₀ (hRG hg₀R)
    have hx₀R : x₀ ∈ verts R := mem_verts_of_mem hg₀R hx₀g₀
    have hsepR : ∀ g ∈ G, ∀ u ∈ g, u ∈ verts R → u ∉ ({w} : Finset α) → g ∈ R := by
      intro g hg u hug huR huw
      refine Finset.mem_sdiff.mpr ⟨hg, fun hgC => ?_⟩
      obtain ⟨g', hg'R, hug'⟩ := mem_verts_iff_exists.mp huR
      exact huw (Finset.mem_singleton.mpr (hcut g' hg'R u hug' (mem_verts_of_mem hgC hug)))
    obtain ⟨s, hs, hsR, -⟩ := exists_reach_of_sep hsepR hx₀R (Finset.mem_singleton_self w)
      (reachable_of_ncomp_one hGc (mem_verts_of_mem (hRG hg₀R) hx₀g₀)
        (mem_verts_of_mem (hCG (mem_verts_iff_exists.mp hwC).choose_spec.1)
          (mem_verts_iff_exists.mp hwC).choose_spec.2))
    rw [Finset.mem_singleton.mp hs] at hsR
    exact hsR
  have hRc : ncomp R = 1 := by
    have hsepR : ∀ g ∈ G, ∀ u ∈ g, u ∈ verts R → u ∉ ({w} : Finset α) → g ∈ R := by
      intro g hg u hug huR huw
      refine Finset.mem_sdiff.mpr ⟨hg, fun hgC => ?_⟩
      obtain ⟨g', hg'R, hug'⟩ := mem_verts_iff_exists.mp huR
      exact huw (Finset.mem_singleton.mpr (hcut g' hg'R u hug' (mem_verts_of_mem hgC hug)))
    have h1 := ncomp_le_of_sep hRG hsepR hGc (Finset.mem_singleton_self w)
      (mem_verts_of_mem (hRG (mem_verts_iff_exists.mp hwR).choose_spec.1)
        (mem_verts_iff_exists.mp hwR).choose_spec.2)
    have h2 : ({w} ∩ verts R).card ≤ 1 := by
      calc ({w} ∩ verts R).card ≤ ({w} : Finset α).card := Finset.card_le_card Finset.inter_subset_left
        _ = 1 := Finset.card_singleton w
    have hpos := one_le_ncomp (fun g hg => hne g (hRG hg)) hGout
    omega
  let G₃ := del R {w}
  have hG₃R : G₃ ⊆ R := Finset.filter_subset _ _
  have hG₃G : G₃ ⊆ G := hG₃R.trans hRG
  have hdw : 1 ≤ deg R w := one_le_deg hwR
  have hcardR : R.card = G₃.card + deg R w := card_eq_card_del_add_deg R w
  have hcardG : G.card = C.card + R.card := by
    have hu : C ∪ R = G := Finset.union_sdiff_of_subset hCG
    rw [← hu, Finset.card_union_of_disjoint hCR_disj]
  have hltC : C.card < H.card := by
    have : 0 < R.card := Finset.card_pos.mpr hGout
    omega
  have hltG₃ : G₃.card < H.card := by
    have : 0 < C.card := Finset.card_pos.mpr hCne
    omega
  have hdisjCG₃ : Disjoint (verts C) (verts G₃) := by
    rw [Finset.disjoint_left]
    intro u huC huG₃
    obtain ⟨g, hgG₃, hug⟩ := mem_verts_iff_exists.mp huG₃
    have hgR : g ∈ R := hG₃R hgG₃
    have huw : u = w := hcut g hgR u hug huC
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp hgG₃).2 (huw ▸ hug) (Finset.mem_singleton_self w)
  -- Vertex count: verts C and verts R overlap ONLY at w!
  have hV_disj : Disjoint (verts C) ((verts R).erase w) := by
    rw [Finset.disjoint_left]
    intro u huC huR
    obtain ⟨huw, huR'⟩ := Finset.mem_erase.mp huR
    obtain ⟨g, hgR, hug⟩ := mem_verts_iff_exists.mp huR'
    exact huw (hcut g hgR u hug huC)
  have hV_sub : verts C ∪ (verts R).erase w ⊆ verts G := by
    intro u hu
    rcases Finset.mem_union.mp hu with huC | huR
    · obtain ⟨g, hgC, hug⟩ := mem_verts_iff_exists.mp huC
      exact mem_verts_of_mem (hCG hgC) hug
    · obtain ⟨g, hgR, hug⟩ := mem_verts_iff_exists.mp (Finset.mem_erase.mp huR).2
      exact mem_verts_of_mem (hRG hgR) hug
  have hcardV : (verts C).card + (verts G₃).card + ((verts R \ verts G₃).erase w).card ≤ (verts G).card := by
    have h1 := Finset.card_le_card hV_sub
    rw [Finset.card_union_of_disjoint hV_disj, Finset.card_erase_of_mem hwR] at h1
    have h2 := card_verts_del hwR
    dsimp [G₃] at *
    omega
  have hcG₃ : ncomp G₃ + ((verts R \ verts G₃).erase w).card ≤ 2 * deg R w := by
    have h1 := ncomp_del_add_lost_le hRc hwR
    have h2 := card_nbrs_le (InK.mono hG hRG).1 w
    dsimp [G₃]
    omega
  -- Transversal: TC (containing w) ∪ T₃ covers ALL of G!
  have hCK : InK C := InK.mono hG hCG
  have hCL : IsLight C := ⟨hCK, hCc, hCl⟩
  obtain ⟨TC, hTC, hwTC⟩ := IsLight.exists_tauSet_mem hH hCL (le_of_lt hltC) hwC
  obtain ⟨T₃, hT₃, -⟩ := exists_tauSet (fun g hg => hne g (hG₃G hg))
  have htr : IsTransversal G (TC ∪ T₃) := by
    intro g hg
    by_cases hgC : g ∈ C
    · obtain ⟨u, hu⟩ := hTC.1 g hgC
      obtain ⟨hug, huT⟩ := Finset.mem_inter.mp hu
      exact ⟨u, Finset.mem_inter.mpr ⟨hug, Finset.mem_union_left _ huT⟩⟩
    · have hgR : g ∈ R := Finset.mem_sdiff.mpr ⟨hg, hgC⟩
      by_cases hwg : w ∈ g
      · exact ⟨w, Finset.mem_inter.mpr ⟨hwg, Finset.mem_union_left _ hwTC⟩⟩
      · have hgG₃ : g ∈ G₃ := Finset.mem_filter.mpr ⟨hgR, Finset.disjoint_singleton_right.mpr hwg⟩
        obtain ⟨u, hu⟩ := hT₃.1 g hgG₃
        obtain ⟨hug, huT⟩ := Finset.mem_inter.mp hu
        exact ⟨u, Finset.mem_inter.mpr ⟨hug, Finset.mem_union_right _ huT⟩⟩
  have htau : tau G ≤ tau C + tau G₃ := by
    calc tau G ≤ (TC ∪ T₃).card := tau_le_card htr
      _ ≤ TC.card + T₃.card := Finset.card_union_le TC T₃
      _ = tau C + tau G₃ := by rw [hTC.2, hT₃.2]
  have hphiC : 0 ≤ phi C := hH.phi_nonneg_lt hCK hltC
  have hphiG₃ : 0 ≤ phi G₃ := hH.phi_nonneg_lt (InK.mono hG hG₃G) hltG₃
  unfold phi at hGphi hphiC hphiG₃
  omega

/-- **Adjacent-Pair Compatibility Lemma**: In any connected `G ∈ 𝒦` with `|G| ≤ |H|` and
`φ(G) ≤ 0`, any two vertices `u ≠ v` on a common edge `f ∈ G` with `deg G u ≥ 2` and
`deg G v ≥ 2` are compatible (belong together to some `τ`-set of `G`). -/
theorem adj_pair_compat {H G : Finset (Finset α)} (hH : MinCounter H)
    (hG : InK G) (hGc : ncomp G = 1) (hm : G.card ≤ H.card) (hGphi : phi G ≤ 0)
    {f : Finset α} (hf : f ∈ G) {u v : α} (huf : u ∈ f) (hvf : v ∈ f) (huv : u ≠ v)
    (hdu : 2 ≤ deg G u) (hdv : 2 ≤ deg G v) :
    ∃ T : Finset α, IsTauSet G T ∧ u ∈ T ∧ v ∈ T := by
  classical
  by_contra hinc
  simp only [not_exists, not_and] at hinc
  have hne := InK.edges_nonempty hG
  let D := del G {u, v}
  have hDG : D ⊆ G := Finset.filter_subset _ _
  have hneD : ∀ e ∈ D, e.Nonempty := fun e he => hne e (hDG he)
  -- Step 1: tau D + 1 = tau G
  have hGL : IsLight G := ⟨hG, hGc, by omega⟩
  have huG : u ∈ verts G := mem_verts_of_mem hf huf
  have hvG : v ∈ verts G := mem_verts_of_mem hf hvf
  have htau_le : tau D + 1 ≤ tau G := by
    have h1 := tau_mono (fun e he => hne e (Finset.mem_filter.mp he).1) (show D ⊆ del G {u} by
      intro e he
      obtain ⟨heG, hd⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨heG, Finset.disjoint_of_subset_right (by simp) hd⟩)
    have h2 := hGL.tau_del hH hm huG
    dsimp [del] at h2
    omega
  have htau_ge : tau G ≤ tau D + 1 := by
    obtain ⟨TD, hTD, -⟩ := exists_tauSet hneD
    have htr : IsTransversal G (insert u (insert v TD)) := by
      intro e he
      by_cases hue : u ∈ e
      · exact ⟨u, Finset.mem_inter.mpr ⟨hue, Finset.mem_insert_self _ _⟩⟩
      · by_cases hve : v ∈ e
        · exact ⟨v, Finset.mem_inter.mpr ⟨hve, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩⟩
        · have heD : e ∈ D := Finset.mem_filter.mpr ⟨he, by simp [hue, hve]⟩
          obtain ⟨z, hz⟩ := hTD.1 e heD
          obtain ⟨hze, hzT⟩ := Finset.mem_inter.mp hz
          exact ⟨z, Finset.mem_inter.mpr ⟨hze, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzT)⟩⟩
    have hle := tau_le_card htr
    have hc1 : (insert u (insert v TD)).card ≤ TD.card + 2 := by
      calc (insert u (insert v TD)).card ≤ (insert v TD).card + 1 := Finset.card_insert_le _ _
        _ ≤ TD.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = TD.card + 2 := by omega
    by_contra hgt
    have heq : (insert u (insert v TD)).card = tau G := by rw [hTD.2] at hc1; omega
    exact hinc (insert u (insert v TD)) ⟨htr, heq⟩ (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have htau : tau G = tau D + 1 := by omega
  -- Step 2: edge count G.card = D.card + deg G u + deg G v - 1
  let Eu := G.filter (u ∈ ·)
  let Ev := G.filter (v ∈ ·)
  have hEuEv : Eu ∩ Ev = {f} := by
    ext e
    simp only [Eu, Ev, Finset.mem_inter, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨heG, hue⟩, ⟨-, hve⟩⟩
      by_contra hne'
      have hsub : ({u, v} : Finset α) ⊆ e ∩ f := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_inter.mpr ⟨hue, huf⟩
        · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_inter.mpr ⟨hve, hvf⟩
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair huv] at h2
      have h1 := hG.1.linear e heG f hf hne'
      omega
    · rintro rfl; exact ⟨⟨hf, huf⟩, ⟨hf, hvf⟩⟩
  have hEsplit : G = D ∪ (Eu ∪ Ev) := by
    ext e
    simp only [D, del, Eu, Ev, Finset.mem_union, Finset.mem_filter, Finset.disjoint_insert_right,
      Finset.disjoint_singleton_right]
    by_cases hue : u ∈ e <;> by_cases hve : v ∈ e <;> tauto
  have hEdisj : Disjoint D (Eu ∪ Ev) := by
    rw [Finset.disjoint_left]
    intro e heD heU
    have hd := (Finset.mem_filter.mp heD).2
    rcases Finset.mem_union.mp heU with h | h
    · exact Finset.disjoint_left.mp hd (Finset.mem_filter.mp h).2 (by simp)
    · exact Finset.disjoint_left.mp hd (Finset.mem_filter.mp h).2 (by simp)
  have hm_eq : G.card + 1 = D.card + deg G u + deg G v := by
    have h1 : G.card = D.card + (Eu ∪ Ev).card := by
      conv_lhs => rw [hEsplit]
      exact Finset.card_union_of_disjoint hEdisj
    have h2 := Finset.card_union_add_card_inter Eu Ev
    rw [hEuEv, Finset.card_singleton] at h2
    have hdu_eq : deg G u = Eu.card := rfl
    have hdv_eq : deg G v = Ev.card := rfl
    omega
  -- Step 3: vertex count
  let I := (verts G \ verts D) \ {u, v}
  have huD : u ∉ verts D := by
    intro h; obtain ⟨e, he, hue⟩ := mem_verts_iff_exists.mp h
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp he).2 hue (by simp)
  have hvD : v ∉ verts D := by
    intro h; obtain ⟨e, he, hve⟩ := mem_verts_iff_exists.mp h
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp he).2 hve (by simp)
  have hn_eq : (verts G).card = (verts D).card + 2 + I.card := by
    have hsub : verts D ⊆ verts G := fun x hx => by
      obtain ⟨e, he, hxe⟩ := mem_verts_iff_exists.mp hx; exact mem_verts_of_mem (hDG he) hxe
    have hsub2 : ({u, v} : Finset α) ⊆ verts G \ verts D := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_sdiff.mpr ⟨huG, huD⟩
      · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_sdiff.mpr ⟨hvG, hvD⟩
    have h1 := Finset.card_sdiff_add_card_eq_card hsub
    have h2 := Finset.card_sdiff_add_card_eq_card hsub2
    rw [Finset.card_pair huv] at h2
    dsimp [I]
    omega
  -- Step 4: boundary set S = verts (Eu ∪ Ev) \ {u, v}, |S| ≤ 2(d_u + d_v) - 3
  let S := verts (Eu ∪ Ev) \ {u, v}
  have hS_card : S.card + 3 ≤ 2 * (deg G u + deg G v) := by
    have hsubS : S ⊆ (f \ {u, v}) ∪ ((Eu.erase f).biUnion (·.erase u)) ∪ ((Ev.erase f).biUnion (·.erase v)) := by
      intro x hx
      obtain ⟨hxV, hxuv⟩ := Finset.mem_sdiff.mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxuv
      obtain ⟨e, heU, hxe⟩ := mem_verts_iff_exists.mp hxV
      by_cases hef : e = f
      · subst hef
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxe, by simp [hxuv]⟩))
      · rcases Finset.mem_union.mp heU with heu | hev
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨e, Finset.mem_erase.mpr ⟨hef, heu⟩, Finset.mem_erase.mpr ⟨hxuv.1, hxe⟩⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨e, Finset.mem_erase.mpr ⟨hef, hev⟩, Finset.mem_erase.mpr ⟨hxuv.2, hxe⟩⟩)
    have hf1 : (f \ {u, v}).card = 1 := by
      have hsub : ({u, v} : Finset α) ⊆ f := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact huf
        · rw [Finset.mem_singleton.mp hx]; exact hvf
      have h := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_pair huv, hG.1.card3 f hf] at h
      omega
    have hEu_b : ((Eu.erase f).biUnion (·.erase u)).card ≤ 2 * (deg G u - 1) := by
      calc ((Eu.erase f).biUnion (·.erase u)).card
          ≤ ∑ e ∈ Eu.erase f, (e.erase u).card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ Eu.erase f, 2 := Finset.sum_le_sum fun e he => by
            have heu := Finset.mem_of_mem_erase he
            have ⟨heG, hue⟩ := Finset.mem_filter.mp heu
            rw [Finset.card_erase_of_mem hue, hG.1.card3 e heG]
        _ = 2 * (Eu.erase f).card := by simp [Nat.mul_comm]
        _ = 2 * (deg G u - 1) := by rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hf, huf⟩)]; rfl
    have hEv_b : ((Ev.erase f).biUnion (·.erase v)).card ≤ 2 * (deg G v - 1) := by
      calc ((Ev.erase f).biUnion (·.erase v)).card
          ≤ ∑ e ∈ Ev.erase f, (e.erase v).card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ Ev.erase f, 2 := Finset.sum_le_sum fun e he => by
            have hev := Finset.mem_of_mem_erase he
            have ⟨heG, hve⟩ := Finset.mem_filter.mp hev
            rw [Finset.card_erase_of_mem hve, hG.1.card3 e heG]
        _ = 2 * (Ev.erase f).card := by simp [Nat.mul_comm]
        _ = 2 * (deg G v - 1) := by rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hf, hvf⟩)]; rfl
    have hle := (Finset.card_le_card hsubS).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    omega
  -- Step 5: Each component C of D meets S in ≥ 1 vertex, and each light C in ≥ 2 vertices (by no_light_cut_vertex)!
  have hI_sub : I ⊆ S := by
    intro x hx
    obtain ⟨hxGD, hxuv⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hxG, hxD⟩ := Finset.mem_sdiff.mp hxGD
    obtain ⟨e, heG, hxe⟩ := mem_verts_iff_exists.mp hxG
    have heU : e ∈ Eu ∪ Ev := by
      rw [hEsplit] at heG
      rcases Finset.mem_union.mp heG with heD | heU
      · exact (hxD (mem_verts_of_mem heD hxe)).elim
      · exact heU
    exact Finset.mem_sdiff.mpr ⟨mem_verts_of_mem heU hxe, hxuv⟩
  have hI_disj_D : Disjoint I (verts D) := by
    rw [Finset.disjoint_left]
    intro x hxI hxD
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxI).1).2 hxD
  have hC_meet : ∀ C ∈ comps D, 1 ≤ (verts C ∩ S).card := by
    intro C hC
    by_contra h0
    have hemp : verts C ∩ S = ∅ := Finset.card_eq_zero.mp (by omega)
    have hcl := isClosedIn_of_mem_comps hC
    have hCG : C ⊆ G := hcl.1.trans hDG
    have hCclG : IsClosedIn G C := by
      refine ⟨hCG, fun e he hmeet => ?_⟩
      obtain ⟨w, hwe, hwC⟩ := Finset.not_disjoint_iff.mp hmeet
      have hwD : w ∈ verts D := by
        obtain ⟨g, hgC, hwg⟩ := mem_verts_iff_exists.mp hwC
        exact mem_verts_of_mem (hcl.1 hgC) hwg
      have hwuv : w ∉ ({u, v} : Finset α) := by
        intro hw; rcases Finset.mem_insert.mp hw with rfl | hw
        · exact huD hwD
        · rw [Finset.mem_singleton.mp hw] at hwD; exact hvD hwD
      rw [hEsplit] at he
      rcases Finset.mem_union.mp he with heD | heU
      · exact hcl.2 e heD hmeet
      · have hwS : w ∈ verts C ∩ S :=
          Finset.mem_inter.mpr ⟨hwC, Finset.mem_sdiff.mpr ⟨mem_verts_of_mem heU hwe, hwuv⟩⟩
        rw [hemp] at hwS; simp at hwS
    -- C is closed in connected G, so C = G, impossible since f ∉ C!
    have hfC : f ∉ C := fun hfC => huD (mem_verts_of_mem (hcl.1 hfC) huf)
    obtain ⟨g₀, hg₀C⟩ := nonempty_of_mem_comps hC
    obtain ⟨x₀, hx₀⟩ := hne g₀ (hCG hg₀C)
    have hreach := reachable_of_ncomp_one hGc (mem_verts_of_mem (hCG hg₀C) hx₀) huG
    have hsep : ∀ g ∈ G, ∀ z ∈ g, z ∈ verts C → z ∉ (∅ : Finset α) → g ∈ C :=
      fun g hg z hzg hzC _ => hCclG.2 g hg (Finset.not_disjoint_iff.mpr ⟨z, hzg, hzC⟩)
    -- simpler: since C is closed in G, G = C ∪ (G \ C) with disjoint verts, contradicting ncomp G = 1
    have hdisj' : Disjoint (verts C) (verts (G \ C)) := by
      rw [Finset.disjoint_left]
      intro z hzC hzR
      obtain ⟨g, hgR, hzg⟩ := mem_verts_iff_exists.mp hzR
      exact (Finset.mem_sdiff.mp hgR).2 (hCclG.2 g (Finset.mem_sdiff.mp hgR).1
        (Finset.not_disjoint_iff.mpr ⟨z, hzg, hzC⟩))
    have hu_eq : C ∪ (G \ C) = G := Finset.union_sdiff_of_subset hCG
    have hnc := ncomp_union_of_disjoint hdisj'
    rw [hu_eq, hGc, ncomp_of_mem_comps hC] at hnc
    have hfR : f ∈ G \ C := Finset.mem_sdiff.mpr ⟨hf, hfC⟩
    have hpos := one_le_ncomp (fun g hg => hne g (Finset.sdiff_subset hg)) ⟨f, hfR⟩
    omega
  have hC_light : ∀ C ∈ comps D, phi C ≤ 4 → 2 ≤ (verts C ∩ S).card := by
    intro C hC hCl
    have hge1 := hC_meet C hC
    by_contra hlt2
    have h1 : (verts C ∩ S).card = 1 := by omega
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp h1
    have hwCS : w ∈ verts C ∩ S := by rw [hw_eq]; exact Finset.mem_singleton_self w
    have hcl := isClosedIn_of_mem_comps hC
    have hCG : C ⊆ G := hcl.1.trans hDG
    have hfC : f ∉ C := fun hfC => huD (mem_verts_of_mem (hcl.1 hfC) huf)
    apply no_light_cut_vertex hH hG hGc hm hGphi hCG (nonempty_of_mem_comps hC)
      (ncomp_of_mem_comps hC) hCl (Finset.mem_inter.mp hwCS).1 ?_ ⟨f, Finset.mem_sdiff.mpr ⟨hf, hfC⟩⟩
    intro g hgR z hzg hzC
    have hgG : g ∈ G := (Finset.mem_sdiff.mp hgR).1
    have hgnotC : g ∉ C := (Finset.mem_sdiff.mp hgR).2
    have hzD : z ∈ verts D := by
      obtain ⟨e, heC, hze⟩ := mem_verts_iff_exists.mp hzC
      exact mem_verts_of_mem (hcl.1 heC) hze
    have hzuv : z ∉ ({u, v} : Finset α) := by
      intro h; rcases Finset.mem_insert.mp h with rfl | h
      · exact huD hzD
      · rw [Finset.mem_singleton.mp h] at hzD; exact hvD hzD
    rw [hEsplit] at hgG
    rcases Finset.mem_union.mp hgG with hgD | hgU
    · exact (hgnotC (hcl.2 g hgD (Finset.not_disjoint_iff.mpr ⟨z, hzg, hzC⟩))).elim
    · have hzCS : z ∈ verts C ∩ S :=
        Finset.mem_inter.mpr ⟨hzC, Finset.mem_sdiff.mpr ⟨mem_verts_of_mem hgU hzg, hzuv⟩⟩
      rw [hw_eq] at hzCS
      exact Finset.mem_singleton.mp hzCS
  -- Step 6: Sum |verts C ∩ S| over C ∈ comps D + |I| ≤ |S|
  let Lc := (comps D).filter (fun C => phi C ≤ 4)
  let Hc := (comps D).filter (fun C => 4 < phi C)
  have hcomp_split : (comps D).card = Lc.card + Hc.card := by
    have hdisj : Disjoint Lc Hc := by
      rw [Finset.disjoint_left]; intro C h1 h2
      have a := (Finset.mem_filter.mp h1).2
      have b := (Finset.mem_filter.mp h2).2; omega
    have hu : Lc ∪ Hc = comps D := by
      ext C; simp only [Lc, Hc, Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (h | h) <;> exact h.1
      · intro hC; by_cases h : phi C ≤ 4
        · exact Or.inl ⟨hC, h⟩
        · exact Or.inr ⟨hC, by omega⟩
    rw [← hu, Finset.card_union_of_disjoint hdisj]
  have hsum_S : 2 * Lc.card + Hc.card + I.card ≤ S.card := by
    have hpw : (comps D : Set (Finset (Finset α))).PairwiseDisjoint (fun C => verts C ∩ S) := by
      intro C₁ h₁ C₂ h₂ hne'
      exact (comps_pairwiseDisjoint D h₁ h₂ hne').mono Finset.inter_subset_left Finset.inter_subset_left
    have hdisjI : Disjoint ((comps D).biUnion (fun C => verts C ∩ S)) I := by
      rw [Finset.disjoint_left]
      intro x hx hxI
      obtain ⟨C, hC, hxCS⟩ := Finset.mem_biUnion.mp hx
      have hxC := (Finset.mem_inter.mp hxCS).1
      obtain ⟨e, heC, hxe⟩ := mem_verts_iff_exists.mp hxC
      exact Finset.disjoint_left.mp hI_disj_D hxI (mem_verts_of_mem ((isClosedIn_of_mem_comps hC).1 heC) hxe)
    have hsubS2 : (comps D).biUnion (fun C => verts C ∩ S) ∪ I ⊆ S := by
      apply Finset.union_subset _ hI_sub
      intro x hx
      obtain ⟨C, _, hxCS⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_inter.mp hxCS).2
    have hcard_union : (∑ C ∈ comps D, (verts C ∩ S).card) + I.card ≤ S.card := by
      have h1 := Finset.card_le_card hsubS2
      rw [Finset.card_union_of_disjoint hdisjI, Finset.card_biUnion hpw] at h1
      exact h1
    have hsum_lb : 2 * Lc.card + Hc.card ≤ ∑ C ∈ comps D, (verts C ∩ S).card := by
      have hdisj : Disjoint Lc Hc := by
        rw [Finset.disjoint_left]; intro C h1 h2
        have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
      have hu : Lc ∪ Hc = comps D := by
        ext C; simp only [Lc, Hc, Finset.mem_union, Finset.mem_filter]; constructor
        · rintro (h | h) <;> exact h.1
        · intro hC; by_cases h : phi C ≤ 4
          · exact Or.inl ⟨hC, h⟩
          · exact Or.inr ⟨hC, by omega⟩
      rw [← hu, Finset.sum_union hdisj]
      have hL : 2 * Lc.card ≤ ∑ C ∈ Lc, (verts C ∩ S).card := by
        calc 2 * Lc.card = ∑ _C ∈ Lc, 2 := by simp [Nat.mul_comm]
          _ ≤ ∑ C ∈ Lc, (verts C ∩ S).card := Finset.sum_le_sum fun C hC =>
              hC_light C (Finset.mem_filter.mp hC).1 (Finset.mem_filter.mp hC).2
      have hH_ : Hc.card ≤ ∑ C ∈ Hc, (verts C ∩ S).card := by
        calc Hc.card = ∑ _C ∈ Hc, 1 := by simp
          _ ≤ ∑ C ∈ Hc, (verts C ∩ S).card := Finset.sum_le_sum fun C hC =>
              hC_meet C (Finset.mem_filter.mp hC).1
      omega
    omega
  -- Step 7: phi sum bound: 5 * Hc.card ≤ ∑ C ∈ comps D, phi C
  have hphi_lb : 5 * (Hc.card : ℤ) ≤ ∑ C ∈ comps D, phi C := by
    have hnn : ∀ C ∈ comps D, 0 ≤ phi C := fun C hC => by
      have hCG : C ⊆ G := (isClosedIn_of_mem_comps hC).1.trans hDG
      have hfC : f ∉ C := fun hfC => huD (mem_verts_of_mem ((isClosedIn_of_mem_comps hC).1 hfC) huf)
      have hlt : C.card < H.card := lt_of_lt_of_le (Finset.card_lt_card ⟨hCG, fun h => hfC (h hf)⟩) hm
      exact hH.phi_nonneg_lt (InK.mono hG hCG) hlt
    calc 5 * (Hc.card : ℤ) = ∑ _C ∈ Hc, (5 : ℤ) := by simp [mul_comm]
      _ ≤ ∑ C ∈ Hc, phi C := Finset.sum_le_sum fun C hC => by
          have := (Finset.mem_filter.mp hC).2; omega
      _ ≤ ∑ C ∈ comps D, phi C := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun C hC _ => hnn C hC)
  have hphi_eq : phi D = ∑ C ∈ comps D, phi C := phi_eq_sum_comps hneD
  have hncD : ncomp D = (comps D).card := ncomp_eq_card_comps D
  rw [← hphi_eq] at hphi_lb
  -- Step 8: Final arithmetic contradiction! 9h + 7i + 4(d_u + d_v) ≤ 15 vs 4(d_u + d_v) ≥ 16!
  unfold phi at hGphi hphi_lb
  omega

end E757SevenThirteenths
