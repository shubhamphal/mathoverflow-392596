module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Equidiameter Triangulations of Convex Polygons

We resolve the question of Nandakumar R (MathOverflow 392596, May 2021) and establish the first
uniform quantitative bounds in the convex setting for the equal-diameter triangulation problem of
A. Bezdek and T. Bisztriczky (2015).

For a strictly convex `n`-gon `P` (`n ≥ 3`) in the Euclidean plane `ℝ²`, let `m_min(P)` denote the
least number of non-degenerate closed triangles with pairwise disjoint interiors, union `P`, and a
common positive Euclidean diameter, and let `f(n) = sup_P m_min(P)` be the worst-case minimax
equidiameter triangulation number over all strictly convex `n`-gons. We prove:

1. **Exact triangle spectrum**: a non-degenerate triangle `T` admits an equidiameter triangular
   dissection of common diameter `r` if and only if `0 < r ≤ diam(T)`.
2. **Convex polygon continuum spectrum**: every strictly convex `n`-gon `P` (`n ≥ 3`) admits a
   threshold `r₀ > 0` such that `P` has an equidiameter triangular dissection of common diameter
   `r` for every `r ∈ (0, r₀]`.
3. **Uniform polynomial upper bound and thin linear bound**: for every `n ≥ 3` and every strictly
   convex `n`-gon `P`, `m_min(P) ≤ 704 * n ^ 3` independently of the shape and aspect ratio of `P`;
   moreover, if `P` lies in a strip of width at most `diam(P) / (10 * n)`, then `m_min(P) ≤ 64 * n`
   via a two-sided flat-base zipper.
4. **Universal and minimax lower bounds**: every equidiameter triangular dissection of any strictly
   convex `n`-gon `P` (allowing arbitrary Steiner points and non-conforming T-junctions) has at
   least `n - 2` triangles, with equality attained for every `n ≥ 3`; for every `n ≥ 5`, explicit
   rational strictly convex `n`-gons force `m_min(P) ≥ 2 * n - 5`, so
   `2 * n - 5 ≤ f(n) ≤ 704 * n ^ 3`.
5. **Exact values `f(3) = 1` and `f(4) = 4` (refutation of Note 1)**: every strictly convex
   quadrilateral satisfies `2 ≤ m_min(P) ≤ 4`, while the integer strictly convex quadrilateral with
   vertices `(0, 0), (8, 0), (7, 3), (6, 5)` admits no equidiameter triangular dissection into at
   most `3` triangles (and we also characterize `m_min(P) = 2` exactly).
6. **Diameter collapse and non-convex blow-up**: for every `n ≥ 6` there exists a strictly convex
   `n`-gon whose admissible common diameters all satisfy `r < (4 / (n - 1)) * diam(P)`; for
   non-convex simple quadrilaterals, `sup_Q m_min(Q) = ∞`.
-/

@[expose] public section

namespace Mathoverflow392596

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- A strictly convex `n`-gon in the Euclidean plane: the closed convex hull of an `n`-element
set of points in strictly convex position. -/
def IsConvexNGon (n : ℕ) (P : Set Plane) : Prop :=
  ∃ V : Finset Plane, V.card = n ∧
    (∀ v ∈ V, v ∉ convexHull ℝ (V.erase v : Set Plane)) ∧
    P = convexHull ℝ (V : Set Plane)

/-- A non-degenerate closed triangle in the Euclidean plane. -/
def IsNondegenerateTriangle (T : Set Plane) : Prop :=
  ∃ a b c : Plane, ¬ Collinear ℝ ({a, b, c} : Set Plane) ∧ T = convexHull ℝ ({a, b, c} : Set Plane)

/-- A dissection of a planar region `P` into `m` non-degenerate closed triangles with pairwise
disjoint interiors, union `P`, and prescribed common Euclidean diameter `r > 0`. -/
def HasEquidiameterTriangulationOfDiam (P : Set Plane) (m : ℕ) (r : ℝ) : Prop :=
  0 < r ∧ ∃ T : Fin m → Set Plane,
    (∀ i, IsNondegenerateTriangle (T i)) ∧
    Pairwise (fun i j => Disjoint (interior (T i)) (interior (T j))) ∧
    (⋃ i, T i) = P ∧
    (∀ i, Metric.diam (T i) = r)

/-- A dissection of a planar region `P` into `m` non-degenerate closed triangles with pairwise
disjoint interiors, union `P`, and some common positive Euclidean diameter. -/
def HasEquidiameterTriangulation (P : Set Plane) (m : ℕ) : Prop :=
  ∃ (T : Fin m → Set Plane) (r : ℝ),
    0 < r ∧
    (∀ i, IsNondegenerateTriangle (T i)) ∧
    Pairwise (fun i j => Disjoint (interior (T i)) (interior (T j))) ∧
    (⋃ i, T i) = P ∧
    (∀ i, Metric.diam (T i) = r)

/-- A non-convex simple quadrilateral in the Euclidean plane, presented as the union of two
non-degenerate triangles `abc` and `acd` with disjoint interiors sharing the internal diagonal
`ac` from `a` to the reflex vertex `c ∈ interior (conv {a, b, d})`. -/
def IsNonconvexSimpleQuadrilateral (Q : Set Plane) : Prop :=
  ∃ a b c d : Plane,
    ¬ Collinear ℝ ({a, b, c} : Set Plane) ∧
    ¬ Collinear ℝ ({a, c, d} : Set Plane) ∧
    Disjoint (interior (convexHull ℝ ({a, b, c} : Set Plane)))
      (interior (convexHull ℝ ({a, c, d} : Set Plane))) ∧
    c ∈ interior (convexHull ℝ ({a, b, d} : Set Plane)) ∧
    Q = convexHull ℝ ({a, b, c} : Set Plane) ∪ convexHull ℝ ({a, c, d} : Set Plane)

/-- The minimum number of equal-diameter non-degenerate triangles into which `P` can be
partitioned. -/
noncomputable def minEquidiameterTriangles (P : Set Plane) : ℕ :=
  sInf {m : ℕ | HasEquidiameterTriangulation P m}

/-- The worst-case (minimax) equidiameter triangulation number `f(n)` over all strictly convex
`n`-gons in the Euclidean plane. -/
noncomputable def minimaxEquidiameterTriangles (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ P : Set Plane, IsConvexNGon n P ∧ minEquidiameterTriangles P = m}

/-! ### Module 1: Planar coordinates, triangles, interiors, diameters, and dissections -/
private noncomputable def pt (x y : ℝ) : Plane := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]
private def px (p : Plane) : ℝ := p.ofLp 0
private def py (p : Plane) : ℝ := p.ofLp 1
private lemma px_pt (x y : ℝ) : px (pt x y) = x := rfl
private lemma py_pt (x y : ℝ) : py (pt x y) = y := rfl
private lemma pt_px_py (p : Plane) : pt (px p) (py p) = p := by
  ext i
  fin_cases i <;> rfl
private lemma pt_ext {p q : Plane} (hx : px p = px q) (hy : py p = py q) : p = q := by
  ext i
  fin_cases i
  · exact hx
  · exact hy
private lemma px_add (p q : Plane) : px (p + q) = px p + px q := rfl
private lemma py_add (p q : Plane) : py (p + q) = py p + py q := rfl
private lemma px_sub (p q : Plane) : px (p - q) = px p - px q := rfl
private lemma py_sub (p q : Plane) : py (p - q) = py p - py q := rfl
private lemma px_neg (p : Plane) : px (-p) = -px p := rfl
private lemma py_neg (p : Plane) : py (-p) = -py p := rfl
private lemma px_smul (t : ℝ) (p : Plane) : px (t • p) = t * px p := rfl
private lemma py_smul (t : ℝ) (p : Plane) : py (t • p) = t * py p := rfl
private lemma px_zero : px 0 = 0 := rfl
private lemma py_zero : py 0 = 0 := rfl
private lemma ct_px : Continuous px :=
  (continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))
private lemma ct_py : Continuous py :=
  (continuous_apply 1).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))
private lemma nsq_eq (p : Plane) : ‖p‖ ^ 2 = px p ^ 2 + py p ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl
private lemma dsq_eq (p q : Plane) :
    dist p q ^ 2 = (px p - px q) ^ 2 + (py p - py q) ^ 2 := by
  rw [dist_eq_norm, nsq_eq, px_sub, py_sub]
private lemma inn_eq (p q : Plane) :
    @inner ℝ Plane _ p q = px p * px q + py p * py q := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial, px, py]
  ring
private lemma apx (p q : Plane) : |px p - px q| ≤ dist p q := by
  rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_iff.mpr ⟨dist_nonneg, ?_⟩; rw [dsq_eq]
  linarith [sq_nonneg (py p - py q)]
private lemma apy (p q : Plane) : |py p - py q| ≤ dist p q := by
  rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_iff.mpr ⟨dist_nonneg, ?_⟩; rw [dsq_eq]
  linarith [sq_nonneg (px p - px q)]
private lemma d_le_add (p q : Plane) :
    dist p q ≤ |px p - px q| + |py p - py q| := by
  have h0 : 0 ≤ |px p - px q| + |py p - py q| := by positivity
  rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq h0]; refine Real.sqrt_le_sqrt ?_; rw [dsq_eq]
  nlinarith [abs_nonneg (px p - px q), abs_nonneg (py p - py q),
    sq_abs (px p - px q), sq_abs (py p - py q)]
private def cross (a b c : Plane) : ℝ :=
  (px b - px a) * (py c - py a) - (py b - py a) * (px c - px a)
private lemma ct_cr (a b : Plane) : Continuous (cross a b) :=
  (continuous_const.mul (ct_py.sub continuous_const)).sub
    (continuous_const.mul (ct_px.sub continuous_const))
private lemma cz0 (a b : Plane) : cross a a b = 0 := by unfold cross; ring
private lemma cz1 (a b : Plane) : cross a b a = 0 := by unfold cross; ring
private lemma cz2 (a b : Plane) : cross a b b = 0 := by unfold cross; ring
private lemma cr_cyc (a b c : Plane) : cross b c a = cross a b c := by
  unfold cross; ring
private lemma cs12 (a b c : Plane) : cross a c b = -cross a b c := by
  unfold cross; ring
private lemma cs01 (a b c : Plane) : cross b a c = -cross a b c := by
  unfold cross; ring
private lemma cr_aff (a b p q : Plane) (t : ℝ) :
    cross a b ((1 - t) • p + t • q) = (1 - t) * cross a b p + t * cross a b q := by
  simp only [cross, px_add, py_add, px_smul, py_smul]; ring
private lemma cr_br (a b p₀ p₁ p₂ : Plane) (w₀ w₁ w₂ : ℝ) (hw : w₀ + w₁ + w₂ = 1) :
    cross a b (w₀ • p₀ + w₁ • p₁ + w₂ • p₂) =
      w₀ * cross a b p₀ + w₁ * cross a b p₁ + w₂ * cross a b p₂ := by
  simp only [cross, px_add, py_add, px_smul, py_smul]
  linear_combination ((px b - px a) * py a - (py b - py a) * px a) * hw
private lemma abs_cr (a b p q : Plane) :
    |cross a b p - cross a b q| ≤ dist a b * dist p q := by
  have h1 : (cross a b p - cross a b q) ^ 2 ≤ dist a b ^ 2 * dist p q ^ 2 := by
    rw [dsq_eq, dsq_eq]; unfold cross
    have hlag : ((px b - px a) * (px p - px q) + (py b - py a) * (py p - py q)) ^ 2 ≥ 0 :=
      sq_nonneg _
    nlinarith
  have h2 : 0 ≤ dist a b * dist p q := by positivity
  nlinarith [sq_abs (cross a b p - cross a b q), abs_nonneg (cross a b p - cross a b q)]
private noncomputable def lerp (a b : Plane) (t : ℝ) : Plane := (1 - t) • a + t • b
private lemma px_lp (a b : Plane) (t : ℝ) : px (lerp a b t) = (1 - t) * px a + t * px b := rfl
private lemma py_lp (a b : Plane) (t : ℝ) : py (lerp a b t) = (1 - t) * py a + t * py b := rfl
private lemma lp0 (a b : Plane) : lerp a b 0 = a := by simp [lerp]
private lemma lp1 (a b : Plane) : lerp a b 1 = b := by simp [lerp]
private lemma lp_seg {a b : Plane} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    lerp a b t ∈ segment ℝ a b :=
  ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩
private lemma dl_l (a b : Plane) {t : ℝ} (ht : 0 ≤ t) :
    dist a (lerp a b t) = t * dist a b := by
  have h : lerp a b t - a = t • (b - a) := by
    unfold lerp
    module
  rw [dist_comm a (lerp a b t), dist_eq_norm, h, norm_smul, Real.norm_of_nonneg ht,
    ← dist_eq_norm, dist_comm]
private lemma dl_r (a b : Plane) {t : ℝ} (ht : t ≤ 1) :
    dist (lerp a b t) b = (1 - t) * dist a b := by
  have h : lerp a b t - b = (1 - t) • (a - b) := by
    unfold lerp
    module
  rw [dist_eq_norm, h, norm_smul, Real.norm_of_nonneg (by linarith), dist_eq_norm]
private lemma dlp_m (p a b : Plane) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist p (lerp a b t) ≤ max (dist p a) (dist p b) := by
  have h : p - lerp a b t = (1 - t) • (p - a) + t • (p - b) := by
    unfold lerp
    module
  calc dist p (lerp a b t)
      = ‖(1 - t) • (p - a) + t • (p - b)‖ := by rw [dist_eq_norm, h]
    _ ≤ ‖(1 - t) • (p - a)‖ + ‖t • (p - b)‖ := norm_add_le _ _
    _ = (1 - t) * dist p a + t * dist p b := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg ht0, dist_eq_norm, dist_eq_norm]
    _ ≤ (1 - t) * max (dist p a) (dist p b) + t * max (dist p a) (dist p b) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = max (dist p a) (dist p b) := by ring
private lemma nt_c (a b c : Plane) :
    ¬ Collinear ℝ ({a, b, c} : Set Plane) ↔ cross a b c ≠ 0 := by
  rw [collinear_iff_of_mem (Set.mem_insert a _)]; constructor
  · intro hnc hcr; apply hnc
    by_cases hab : b = a
    · refine ⟨c - a, fun p hp => ?_⟩
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [hab]⟩
      · exact ⟨1, by simp⟩
    · refine ⟨b - a, fun p hp => ?_⟩
      rcases hp with rfl | rfl | hp
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · rw [Set.mem_singleton_iff.mp hp]
        have hne : px b - px a ≠ 0 ∨ py b - py a ≠ 0 := by
          by_cases hx : px b - px a = 0
          · right
            intro hy; exact hab (pt_ext (by linarith) (by linarith))
          · exact Or.inl hx
        rcases hne with hx | hy
        · refine ⟨(px c - px a) / (px b - px a), ?_⟩
          apply pt_ext
          · change px c = ((px c - px a) / (px b - px a)) * (px b - px a) + px a; field_simp; ring
          · change py c = ((px c - px a) / (px b - px a)) * (py b - py a) + py a
            have hcy : (py c - py a) * (px b - px a) = (px c - px a) * (py b - py a) := by
              unfold cross at hcr; linarith
            field_simp; linarith
        · refine ⟨(py c - py a) / (py b - py a), ?_⟩
          apply pt_ext
          · change px c = ((py c - py a) / (py b - py a)) * (px b - px a) + px a
            have hcx : (px c - px a) * (py b - py a) = (py c - py a) * (px b - px a) := by
              unfold cross at hcr; linarith
            field_simp; linarith
          · change py c = ((py c - py a) / (py b - py a)) * (py b - py a) + py a; field_simp; ring
  · intro hcr ⟨v, hv⟩
    obtain ⟨tb, htb⟩ := hv b (Set.mem_insert_of_mem _ (Set.mem_insert b _))
    obtain ⟨tc, htc⟩ := hv c (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_singleton c)))
    apply hcr
    have hbx : px b - px a = tb * px v := by
      have : px b = tb * px v + px a := congrArg px htb; linarith
    have hby : py b - py a = tb * py v := by
      have : py b = tb * py v + py a := congrArg py htb; linarith
    have hcx : px c - px a = tc * px v := by
      have : px c = tc * px v + px a := congrArg px htc; linarith
    have hcy : py c - py a = tc * py v := by
      have : py c = tc * py v + py a := congrArg py htc; linarith
    unfold cross; rw [hbx, hby, hcx, hcy]; ring
private def tri (a b c : Plane) : Set Plane := convexHull ℝ ({a, b, c} : Set Plane)
private lemma ct0 {a b c : Plane} : a ∈ tri a b c := subset_convexHull ℝ _ (Set.mem_insert a _)
private lemma ct1 {a b c : Plane} : b ∈ tri a b c :=
  subset_convexHull ℝ _ (Set.mem_insert_of_mem a (Set.mem_insert b _))
private lemma ct2 {a b c : Plane} : c ∈ tri a b c :=
  subset_convexHull ℝ _ (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b rfl))
private lemma isNd_tri {a b c : Plane} (h : cross a b c ≠ 0) :
    IsNondegenerateTriangle (tri a b c) :=
  ⟨a, b, c, (nt_c a b c).mpr h, rfl⟩
private lemma mem_tri (a b c p : Plane) :
    p ∈ tri a b c ↔ ∃ w₀ w₁ w₂ : ℝ,
      0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
      p = w₀ • a + w₁ • b + w₂ • c := by
  unfold tri; constructor
  · intro hp
    have hconv : Convex ℝ {q : Plane | ∃ w₀ w₁ w₂ : ℝ,
        0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        q = w₀ • a + w₁ • b + w₂ • c} := by
      rintro q₁ ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hu, rfl⟩
        q₂ ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hv, rfl⟩ s t hs ht hst
      refine ⟨s * u₀ + t * v₀, s * u₁ + t * v₁, s * u₂ + t * v₂,
        by positivity, by positivity, by positivity, by nlinarith, ?_⟩
      module
    have hsub : ({a, b, c} : Set Plane) ⊆ {q : Plane | ∃ w₀ w₁ w₂ : ℝ,
        0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        q = w₀ • a + w₁ • b + w₂ • c} := by
      rintro q (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    exact convexHull_min hsub hconv hp
  · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
    have ha : a ∈ convexHull ℝ ({a, b, c} : Set Plane) := ct0
    have hb : b ∈ convexHull ℝ ({a, b, c} : Set Plane) := ct1
    have hc : c ∈ convexHull ℝ ({a, b, c} : Set Plane) := ct2
    by_cases h12 : w₁ + w₂ = 0
    · have hw1 : w₁ = 0 := by linarith
      have hw2 : w₂ = 0 := by linarith
      have hw0 : w₀ = 1 := by linarith
      simpa [hw0, hw1, hw2] using ha
    · have h12pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
      have hbc : (w₁ / (w₁ + w₂)) • b + (w₂ / (w₁ + w₂)) • c ∈
          convexHull ℝ ({a, b, c} : Set Plane) :=
        convex_convexHull ℝ _ hb hc
          (div_nonneg hw₁ h12pos.le) (div_nonneg hw₂ h12pos.le) (by rw [← add_div, div_self h12])
      have hcomb : w₀ • a + (w₁ + w₂) • ((w₁ / (w₁ + w₂)) • b + (w₂ / (w₁ + w₂)) • c) ∈
          convexHull ℝ ({a, b, c} : Set Plane) :=
        convex_convexHull ℝ _ ha hbc hw₀ h12pos.le (by linarith)
      have heq : w₀ • a + (w₁ + w₂) • ((w₁ / (w₁ + w₂)) • b + (w₂ / (w₁ + w₂)) • c) =
          w₀ • a + w₁ • b + w₂ • c := by
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12,
          add_assoc]
      rwa [heq] at hcomb
private lemma bary_id {a b c : Plane} (h : cross a b c ≠ 0) (p : Plane) :
    let w₀ := cross b c p / cross a b c; let w₁ := cross c a p / cross a b c
    let w₂ := cross a b p / cross a b c
    w₀ + w₁ + w₂ = 1 ∧ p = w₀ • a + w₁ • b + w₂ • c := by
  refine ⟨?_, ?_⟩
  · field_simp; unfold cross; ring
  · apply pt_ext
    · simp only [px_add, px_smul]; field_simp; unfold cross; ring
    · simp only [py_add, py_smul]; field_simp; unfold cross; ring
private lemma mt_nn {a b c : Plane} (h : cross a b c ≠ 0) (p : Plane) :
    p ∈ tri a b c ↔
      0 ≤ cross b c p / cross a b c ∧
      0 ≤ cross c a p / cross a b c ∧
      0 ≤ cross a b p / cross a b c := by
  constructor
  · rw [mem_tri]
    rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
    have h0 : cross b c (w₀ • a + w₁ • b + w₂ • c) = w₀ * cross a b c := by
      rw [cr_br b c a b c w₀ w₁ w₂ hsum]; unfold cross; ring
    have h1 : cross c a (w₀ • a + w₁ • b + w₂ • c) = w₁ * cross a b c := by
      rw [cr_br c a a b c w₀ w₁ w₂ hsum]; unfold cross; ring
    have h2 : cross a b (w₀ • a + w₁ • b + w₂ • c) = w₂ * cross a b c := by
      rw [cr_br a b a b c w₀ w₁ w₂ hsum]; unfold cross; ring
    rw [h0, h1, h2, mul_div_cancel_right₀ _ h, mul_div_cancel_right₀ _ h,
      mul_div_cancel_right₀ _ h]
    exact ⟨hw₀, hw₁, hw₂⟩
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨hsum, heq⟩ := bary_id h p
    exact (mem_tri a b c p).mpr ⟨_, _, _, h0, h1, h2, hsum, heq⟩
private lemma int_tri_eq {a b c : Plane} (h : cross a b c ≠ 0) :
    interior (tri a b c) =
      {p : Plane | 0 < cross b c p / cross a b c ∧
        0 < cross c a p / cross a b c ∧
        0 < cross a b p / cross a b c} := by
  let U : Set Plane := {p | 0 < cross b c p / cross a b c ∧
    0 < cross c a p / cross a b c ∧ 0 < cross a b p / cross a b c}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const ((ct_cr b c).div_const _)).inter
      ((isOpen_lt continuous_const ((ct_cr c a).div_const _)).inter
        (isOpen_lt continuous_const ((ct_cr a b).div_const _)))
  have hU_sub : U ⊆ tri a b c := fun p ⟨h0, h1, h2⟩ =>
    (mt_nn h p).mpr ⟨h0.le, h1.le, h2.le⟩
  apply Set.Subset.antisymm
  · intro p hp
    have hpmem : p ∈ tri a b c := interior_subset hp
    obtain ⟨h0, h1, h2⟩ := (mt_nn h p).mp hpmem
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    refine ⟨?_, ?_, ?_⟩
    · refine lt_of_le_of_ne h0 fun heq => ?_
      have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun hab =>
        h (hab ▸ cz0 ..))
      let t := ε / (2 * ‖a - b‖)
      have ht : 0 < t := by positivity
      let q := p - t • (a - b)
      have hq : q ∈ tri a b c := hball (by
        rw [Metric.mem_ball, dist_eq_norm, show q - p = (-t) • (a - b) by simp [q], norm_smul,
          Real.norm_eq_abs, abs_neg, abs_of_pos ht]
        have : t * ‖a - b‖ = ε / 2 := by simp only [t]; field_simp
        linarith)
      have hq0 := ((mt_nn h q).mp hq).1
      have hcq : cross b c q = cross b c p - t * cross a b c := by
        simp only [q, cross, px_sub, py_sub, px_smul, py_smul]; ring
      rw [hcq, sub_div, ← heq, mul_div_cancel_right₀ _ h] at hq0; linarith
    · refine lt_of_le_of_ne h1 fun heq => ?_
      have hpos : 0 < ‖b - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun hbc =>
        h (hbc ▸ cz2 ..))
      let t := ε / (2 * ‖b - c‖)
      have ht : 0 < t := by positivity
      let q := p - t • (b - c)
      have hq : q ∈ tri a b c := hball (by
        rw [Metric.mem_ball, dist_eq_norm, show q - p = (-t) • (b - c) by simp [q], norm_smul,
          Real.norm_eq_abs, abs_neg, abs_of_pos ht]
        have : t * ‖b - c‖ = ε / 2 := by simp only [t]; field_simp
        linarith)
      have hq1 := ((mt_nn h q).mp hq).2.1
      have hcq : cross c a q = cross c a p - t * cross a b c := by
        simp only [q, cross, px_sub, py_sub, px_smul, py_smul]; ring
      rw [hcq, sub_div, ← heq, mul_div_cancel_right₀ _ h] at hq1; linarith
    · refine lt_of_le_of_ne h2 fun heq => ?_
      have hpos : 0 < ‖c - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun hca =>
        h (hca ▸ cz1 ..))
      let t := ε / (2 * ‖c - a‖)
      have ht : 0 < t := by positivity
      let q := p - t • (c - a)
      have hq : q ∈ tri a b c := hball (by
        rw [Metric.mem_ball, dist_eq_norm, show q - p = (-t) • (c - a) by simp [q], norm_smul,
          Real.norm_eq_abs, abs_neg, abs_of_pos ht]
        have : t * ‖c - a‖ = ε / 2 := by simp only [t]; field_simp
        linarith)
      have hq2 := ((mt_nn h q).mp hq).2.2
      have hcq : cross a b q = cross a b p - t * cross a b c := by
        simp only [q, cross, px_sub, py_sub, px_smul, py_smul]; ring
      rw [hcq, sub_div, ← heq, mul_div_cancel_right₀ _ h] at hq2; linarith
  · exact interior_maximal hU_sub hU_open
private lemma int_tri_ne {a b c : Plane} (h : cross a b c ≠ 0) :
    (interior (tri a b c)).Nonempty := by
  refine ⟨(1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c, ?_⟩
  rw [int_tri_eq h]
  have hsum : (1 / 3 : ℝ) + 1 / 3 + 1 / 3 = 1 := by norm_num
  have h0 : cross b c ((1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c) =
      (1 / 3) * cross a b c := by
    rw [cr_br b c a b c _ _ _ hsum]; unfold cross; ring
  have h1 : cross c a ((1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c) =
      (1 / 3) * cross a b c := by
    rw [cr_br c a a b c _ _ _ hsum]; unfold cross; ring
  have h2 : cross a b ((1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • c) =
      (1 / 3) * cross a b c := by
    rw [cr_br a b a b c _ _ _ hsum]; unfold cross; ring
  change 0 < _ ∧ 0 < _ ∧ 0 < _; rw [h0, h1, h2, mul_div_cancel_right₀ _ h]; norm_num
private lemma mt_pos {a b c : Plane} (h : 0 < cross a b c) (p : Plane) :
    p ∈ tri a b c ↔ 0 ≤ cross b c p ∧ 0 ≤ cross c a p ∧ 0 ≤ cross a b p := by
  rw [mt_nn h.ne']; simp only [div_nonneg_iff]
  exact ⟨fun ⟨h0, h1, h2⟩ =>
    ⟨(h0.resolve_right fun hc => by linarith [hc.2]).1,
     (h1.resolve_right fun hc => by linarith [hc.2]).1,
     (h2.resolve_right fun hc => by linarith [hc.2]).1⟩,
    fun ⟨h0, h1, h2⟩ => ⟨Or.inl ⟨h0, h.le⟩, Or.inl ⟨h1, h.le⟩, Or.inl ⟨h2, h.le⟩⟩⟩
private lemma it_pos {a b c : Plane} (h : 0 < cross a b c) :
    interior (tri a b c) =
      {p : Plane | 0 < cross b c p ∧ 0 < cross c a p ∧ 0 < cross a b p} := by
  rw [int_tri_eq h.ne']; ext p; change (0 < _ ∧ 0 < _ ∧ 0 < _) ↔ _; simp only [div_pos_iff]
  exact ⟨fun ⟨h0, h1, h2⟩ =>
    ⟨(h0.resolve_right fun hc => by linarith [hc.2]).1,
     (h1.resolve_right fun hc => by linarith [hc.2]).1,
     (h2.resolve_right fun hc => by linarith [hc.2]).1⟩,
    fun ⟨h0, h1, h2⟩ => ⟨Or.inl ⟨h0, h⟩, Or.inl ⟨h1, h⟩, Or.inl ⟨h2, h⟩⟩⟩
private lemma dl_h {S : Set Plane} {q : Plane} {M : ℝ}
    (hS : ∀ x ∈ S, dist x q ≤ M) {p : Plane} (hp : p ∈ convexHull ℝ S) :
    dist p q ≤ M := by
  have hsub : S ⊆ Metric.closedBall q M := fun x hx => Metric.mem_closedBall.mpr (hS x hx)
  exact Metric.mem_closedBall.mp (convexHull_min hsub (convex_closedBall q M) hp)
private lemma bd_hl (V : Finset Plane) :
    Bornology.IsBounded (convexHull ℝ (V : Set Plane)) := by
  rw [Metric.isBounded_iff]
  by_cases hV : V.Nonempty
  · obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ V, dist x 0 ≤ M := by
      obtain ⟨w, hw, hmax⟩ := V.exists_max_image (fun x => dist x 0) hV; exact ⟨dist w 0, hmax⟩
    refine ⟨2 * M, fun {x} hx {y} hy => ?_⟩
    have hx0 : dist x 0 ≤ M := dl_h hM hx; have hy0 : dist y 0 ≤ M := dl_h hM hy
    linarith [dist_triangle_right x y (0 : Plane)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hV]; exact ⟨0, by simp⟩
private lemma bd_tr (a b c : Plane) : Bornology.IsBounded (tri a b c) := by
  classical
  have h : ({a, b, c} : Set Plane) = (({a, b, c} : Finset Plane) : Set Plane) := by simp
  unfold tri; rw [h]; exact bd_hl _
private lemma dm_h {V : Finset Plane} (hV : V.Nonempty) :
    ∃ u ∈ V, ∃ v ∈ V, Metric.diam (convexHull ℝ (V : Set Plane)) = dist u v := by
  classical
  let pairs := V ×ˢ V
  obtain ⟨⟨u, v⟩, huv, hmax⟩ := pairs.exists_max_image (fun p => dist p.1 p.2) (hV.product hV)
  rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
  refine ⟨u, hu, v, hv, le_antisymm ?_ ?_⟩
  · refine Metric.diam_le_of_forall_dist_le dist_nonneg fun x hx y hy => ?_
    refine dl_h (fun a ha => ?_) hx
    rw [dist_comm]
    refine dl_h (fun b hb => ?_) hy
    rw [dist_comm]; exact hmax (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩)
  · exact Metric.dist_le_diam_of_mem (bd_hl V)
      (subset_convexHull ℝ _ hu) (subset_convexHull ℝ _ hv)
private lemma dm_tr (a b c : Plane) :
    Metric.diam (tri a b c) = max (dist a b) (max (dist b c) (dist c a)) := by
  let M := max (dist a b) (max (dist b c) (dist c a))
  have hM : 0 ≤ M := le_trans dist_nonneg (le_max_left _ _)
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le hM fun x hx y hy => ?_
    refine dl_h (fun u hu => ?_) hx
    rw [dist_comm]
    refine dl_h (fun v hv => ?_) hy
    have hpair : ∀ u ∈ ({a, b, c} : Set Plane), ∀ v ∈ ({a, b, c} : Set Plane), dist v u ≤ M := by
      intro p hp q hq; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · simpa using hM
      · rw [dist_comm]; exact le_max_left _ _
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
      · exact le_max_left _ _
      · simpa using hM
      · rw [dist_comm]; exact le_trans (le_max_left _ _) (le_max_right _ _)
      · rw [dist_comm]; exact le_trans (le_max_right _ _) (le_max_right _ _)
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · simpa using hM
    exact hpair u hu v hv
  · have hbdd := bd_tr a b c
    have ha : a ∈ tri a b c := ct0
    have hb : b ∈ tri a b c := ct1
    have hc : c ∈ tri a b c := ct2
    refine max_le (Metric.dist_le_diam_of_mem hbdd ha hb)
      (max_le (Metric.dist_le_diam_of_mem hbdd hb hc)
        (Metric.dist_le_diam_of_mem hbdd hc ha))
private lemma tri_p12 (a b c : Plane) : tri a c b = tri a b c := by
  unfold tri; congr 1; ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm]
private lemma tr_01 (a b c : Plane) : tri b a c = tri a b c := by
  unfold tri; congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_left_comm]
private lemma tr_cy (a b c : Plane) : tri b c a = tri a b c := by
  rw [tri_p12, tr_01]
private lemma dj_sp {a₁ b₁ c₁ a₂ b₂ c₂ u v : Plane}
    (h1 : cross a₁ b₁ c₁ ≠ 0) (huv : u ≠ v)
    (ha1 : 0 ≤ cross u v a₁) (hb1 : 0 ≤ cross u v b₁) (hc1 : 0 ≤ cross u v c₁)
    (ha2 : cross u v a₂ ≤ 0) (hb2 : cross u v b₂ ≤ 0) (hc2 : cross u v c₂ ≤ 0) :
    Disjoint (interior (tri a₁ b₁ c₁)) (interior (tri a₂ b₂ c₂)) := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  have hpos : 0 < cross u v p := by
    rw [int_tri_eq h1] at hp1
    obtain ⟨hw0, hw1, hw2⟩ := hp1; obtain ⟨hsum, heq⟩ := bary_id h1 p
    have hval : cross u v p =
        (cross b₁ c₁ p / cross a₁ b₁ c₁) * cross u v a₁ +
        (cross c₁ a₁ p / cross a₁ b₁ c₁) * cross u v b₁ +
        (cross a₁ b₁ p / cross a₁ b₁ c₁) * cross u v c₁ := by
      conv_lhs => rw [heq]
      exact cr_br u v a₁ b₁ c₁ _ _ _ hsum
    have hnotall : ¬ (cross u v a₁ = 0 ∧ cross u v b₁ = 0 ∧ cross u v c₁ = 0) := by
      rintro ⟨ez1, ez2, ez3⟩; apply h1
      have hdx : px v - px u ≠ 0 ∨ py v - py u ≠ 0 := by
        by_cases hx : px v - px u = 0
        · right; intro hy; exact huv (pt_ext (by linarith) (by linarith))
        · exact Or.inl hx
      unfold cross at ez1 ez2 ez3 ⊢
      rcases hdx with hx | hy
      · apply mul_left_cancel₀ hx
        linear_combination
          (px b₁ - px a₁) * (ez3 - ez1) - (px c₁ - px a₁) * (ez2 - ez1)
      · apply mul_left_cancel₀ hy
        linear_combination
          (py b₁ - py a₁) * (ez3 - ez1) - (py c₁ - py a₁) * (ez2 - ez1)
    by_cases ez1 : cross u v a₁ = 0
    · by_cases ez2 : cross u v b₁ = 0
      · have ez3 : 0 < cross u v c₁ := lt_of_le_of_ne hc1 fun e => hnotall ⟨ez1, ez2, e.symm⟩
        nlinarith
      · have : 0 < cross u v b₁ := lt_of_le_of_ne hb1 (Ne.symm ez2)
        nlinarith
    · have : 0 < cross u v a₁ := lt_of_le_of_ne ha1 (Ne.symm ez1)
      nlinarith
  have hneg : cross u v p ≤ 0 := by
    obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩ := (mem_tri _ _ _ p).mp (interior_subset hp2)
    rw [cr_br u v a₂ b₂ c₂ w₀ w₁ w₂ hsum]; nlinarith
  linarith
private lemma sp_t {a b c : Plane} (h : cross a b c ≠ 0) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    cross a (lerp a b t) c ≠ 0 ∧
    cross (lerp a b t) b c ≠ 0 ∧
    Disjoint (interior (tri a (lerp a b t) c)) (interior (tri (lerp a b t) b c)) ∧
    tri a (lerp a b t) c ∪ tri (lerp a b t) b c = tri a b c := by
  let p := lerp a b t
  have h1 : cross a p c = t * cross a b c := by
    simp only [p, lerp, cross, px_add, py_add, px_smul, py_smul]; ring
  have h2 : cross p b c = (1 - t) * cross a b c := by
    simp only [p, lerp, cross, px_add, py_add, px_smul, py_smul]; ring
  have hne1 : cross a p c ≠ 0 := by rw [h1]; exact mul_ne_zero ht0.ne' h
  have hne2 : cross p b c ≠ 0 := by rw [h2]; exact mul_ne_zero (by linarith) h
  have hpc : p ≠ c := fun hpc => hne1 (by rw [hpc]; unfold cross; ring)
  have hdisj : Disjoint (interior (tri a p c)) (interior (tri p b c)) := by
    have hca : cross p c a = t * cross a b c := by
      simp only [p, lerp, cross, px_add, py_add, px_smul, py_smul]; ring
    have hcb : cross p c b = -(1 - t) * cross a b c := by
      simp only [p, lerp, cross, px_add, py_add, px_smul, py_smul]; ring
    have hcp : cross p c p = 0 := cz1 _ _
    have hcc : cross p c c = 0 := cz2 _ _
    rcases lt_or_gt_of_ne h with hneg | hpos
    · exact (dj_sp hne2 hpc
        (by linarith) (by nlinarith) (by linarith)
        (by nlinarith) (by linarith) (by linarith)).symm
    · exact dj_sp hne1 hpc
        (by nlinarith) (by linarith) (by linarith)
        (by linarith) (by nlinarith) (by linarith)
  refine ⟨hne1, hne2, hdisj, Set.Subset.antisymm ?_ ?_⟩
  · have hp : p ∈ tri a b c :=
      (mem_tri a b c p).mpr ⟨1 - t, t, 0, by linarith, ht0.le, le_rfl, by ring, by simp [p,
        lerp]⟩
    have ha : a ∈ tri a b c := ct0
    have hb : b ∈ tri a b c := ct1
    have hc : c ∈ tri a b c := ct2
    refine Set.union_subset (convexHull_min ?_ (convex_convexHull ℝ _))
      (convexHull_min ?_ (convex_convexHull ℝ _))
    · rintro x (rfl | rfl | rfl) <;> assumption
    · rintro x (rfl | rfl | rfl) <;> assumption
  · intro q hq
    obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩ := (mem_tri a b c q).mp hq
    by_cases hle : w₁ ≤ t * (w₀ + w₁)
    · left
      refine (mem_tri a p c _).mpr
        ⟨w₀ + w₁ - w₁ / t, w₁ / t, w₂, ?_, by positivity, hw₂, by linarith, ?_⟩
      · rw [sub_nonneg, div_le_iff₀ ht0]; linarith
      · simp only [p, lerp]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp; ring
    · right
      have hgt : t * (w₀ + w₁) < w₁ := lt_of_not_ge hle
      have h1t : 0 < 1 - t := by linarith
      have hw0le : w₀ ≤ (1 - t) * (w₀ + w₁) := by linarith
      refine (mem_tri p b c _).mpr
        ⟨w₀ / (1 - t), w₀ + w₁ - w₀ / (1 - t), w₂, by positivity, ?_, hw₂, by linarith, ?_⟩
      · rw [sub_nonneg, div_le_iff₀ h1t]; linarith
      · simp only [p, lerp]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp; ring
private def TriCut (P : Set Plane) (r : ℝ)
    (L : List (Plane × Plane × Plane)) : Prop :=
  0 < r ∧
  (∀ t ∈ L, cross t.1 t.2.1 t.2.2 ≠ 0) ∧
  (∀ t ∈ L, Metric.diam (tri t.1 t.2.1 t.2.2) = r) ∧
  L.Pairwise (fun t₁ t₂ =>
    Disjoint (interior (tri t₁.1 t₁.2.1 t₁.2.2)) (interior (tri t₂.1 t₂.2.1 t₂.2.2))) ∧
  (⋃ t ∈ L, tri t.1 t.2.1 t.2.2) = P
private lemma TriCut.toHasOfDiam {P : Set Plane} {r : ℝ}
    {L : List (Plane × Plane × Plane)} (h : TriCut P r L) :
    HasEquidiameterTriangulationOfDiam P L.length r := by
  rcases h with ⟨hr, hnd, hdiam, hpw, hunion⟩
  refine ⟨hr, fun i => tri (L.get i).1 (L.get i).2.1 (L.get i).2.2, ?_, ?_, ?_, ?_⟩
  · intro i; exact isNd_tri (hnd _ (List.get_mem L i))
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact List.pairwise_iff_get.mp hpw i j hlt
    · exact (List.pairwise_iff_get.mp hpw j i hgt).symm
  · ext x; simp only [Set.mem_iUnion, ← hunion]; constructor
    · rintro ⟨i, hi⟩; exact ⟨L.get i, List.get_mem L i, hi⟩
    · rintro ⟨t, ht, hx⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ht; exact ⟨i, hx⟩
  · intro i; exact hdiam _ (List.get_mem L i)
private lemma od_has {P : Set Plane} {m : ℕ} {r : ℝ}
    (h : HasEquidiameterTriangulationOfDiam P m r) :
    HasEquidiameterTriangulation P m := by
  rcases h with ⟨hr, T, hnd, hpw, hunion, hdiam⟩
  exact ⟨T, r, hr, hnd, hpw, hunion, hdiam⟩
private lemma TriCut.single {a b c : Plane} {r : ℝ}
    (hr : 0 < r) (hnd : cross a b c ≠ 0) (hd : Metric.diam (tri a b c) = r) :
    TriCut (tri a b c) r [(a, b, c)] := by
  refine ⟨hr, ?_, ?_, List.pairwise_singleton _ _, ?_⟩
  · rintro t ht; rw [List.mem_singleton.mp ht]; exact hnd
  · rintro t ht; rw [List.mem_singleton.mp ht]; exact hd
  · simp
private lemma TriCut.append {P₁ P₂ : Set Plane} {r : ℝ}
    {L₁ L₂ : List (Plane × Plane × Plane)}
    (h1 : TriCut P₁ r L₁) (h2 : TriCut P₂ r L₂)
    (hdisj : Disjoint (interior P₁) (interior P₂)) :
    TriCut (P₁ ∪ P₂) r (L₁ ++ L₂) := by
  rcases h1 with ⟨hr, hnd1, hd1, hpw1, hu1⟩
  rcases h2 with ⟨_, hnd2, hd2, hpw2, hu2⟩
  refine ⟨hr, ?_, ?_, List.pairwise_append.mpr ⟨hpw1, hpw2, ?_⟩, ?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact hnd1 t h
    · exact hnd2 t h
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact hd1 t h
    · exact hd2 t h
  · intro t₁ ht₁ t₂ ht₂
    have hs1 : interior (tri t₁.1 t₁.2.1 t₁.2.2) ⊆ interior P₁ :=
      interior_mono (fun x hx => by rw [← hu1]; exact Set.mem_biUnion ht₁ hx)
    have hs2 : interior (tri t₂.1 t₂.2.1 t₂.2.2) ⊆ interior P₂ :=
      interior_mono (fun x hx => by rw [← hu2]; exact Set.mem_biUnion ht₂ hx)
    exact hdisj.mono hs1 hs2
  · ext x; simp only [List.mem_append, Set.mem_iUnion, Set.mem_union, ← hu1, ← hu2]; constructor
    · rintro ⟨t, ht | ht, hx⟩
      · exact Or.inl ⟨t, ht, hx⟩
      · exact Or.inr ⟨t, ht, hx⟩
    · rintro (⟨t, ht, hx⟩ | ⟨t, ht, hx⟩)
      · exact ⟨t, Or.inl ht, hx⟩
      · exact ⟨t, Or.inr ht, hx⟩
private lemma TriCut.cg_s {P₁ P₂ : Set Plane} {r : ℝ}
    {L : List (Plane × Plane × Plane)} (h : TriCut P₁ r L) (heq : P₁ = P₂) :
    TriCut P₂ r L :=
  heq ▸ h
private lemma TriCut.biUnion_fin {k : ℕ} {P : Fin k → Set Plane} {r : ℝ}
    {L : Fin k → List (Plane × Plane × Plane)} (hr : 0 < r)
    (hL : ∀ i, TriCut (P i) r (L i))
    (hpw : Pairwise (fun i j => Disjoint (interior (P i)) (interior (P j)))) :
    TriCut (⋃ i, P i) r ((List.finRange k).flatMap L) := by
  refine ⟨hr, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ht; exact (hL i).2.1 t hi
  · intro t ht
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp ht; exact (hL i).2.2.1 t hi
  · rw [List.pairwise_flatMap]
    refine ⟨fun i _ => (hL i).2.2.2.1, ?_⟩
    exact (List.nodup_finRange k).imp fun {i j} hij t₁ ht₁ t₂ ht₂ =>
      (hpw hij).mono
        (interior_mono (fun x hx => by rw [← (hL i).2.2.2.2]; exact Set.mem_biUnion ht₁ hx))
        (interior_mono (fun x hx => by rw [← (hL j).2.2.2.2]; exact Set.mem_biUnion ht₂ hx))
  · ext x; simp only [List.mem_flatMap, List.mem_finRange, true_and, Set.mem_iUnion]; constructor
    · rintro ⟨t, ⟨i, hi⟩, hx⟩; refine ⟨i, ?_⟩; rw [← (hL i).2.2.2.2]; exact Set.mem_biUnion hi hx
    · rintro ⟨i, hx⟩; rw [← (hL i).2.2.2.2] at hx
      obtain ⟨t, hi, hxt⟩ := Set.mem_iUnion₂.mp hx; exact ⟨t, ⟨i, hi⟩, hxt⟩

/-! #### Planar similarity maps (isometries composed with positive dilation) -/
private lemma ex_su {u v : Plane} (huv : u ≠ v) :
    ∃ (Φ : Plane ≃ᵃ[ℝ] Plane),
      let d := dist u v
      0 < d ∧
      (∀ p q, dist (Φ p) (Φ q) = dist p q / d) ∧
      Φ u = pt 0 0 ∧ Φ v = pt 1 0 := by
  let d := dist u v; have hd : 0 < d := dist_pos.mpr huv; let cx := (px v - px u) / d
  let cy := (py v - py u) / d
  have hunit : cx ^ 2 + cy ^ 2 = 1 := by
    simp only [cx, cy]; field_simp; rw [dsq_eq, add_comm]; ring
  let f : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p => pt ((cx * px p + cy * py p) / d) ((-cy * px p + cx * py p) / d)
      map_add' := fun p q => by
        apply pt_ext <;> simp only [px_pt, py_pt, px_add, py_add] <;> ring
      map_smul' := fun t p => by
        apply pt_ext <;> simp only [px_pt, py_pt, px_smul, py_smul, RingHom.id_apply] <;> ring }
  let g : Plane →ₗ[ℝ] Plane :=
    { toFun := fun q => pt (d * (cx * px q - cy * py q)) (d * (cy * px q + cx * py q))
      map_add' := fun p q => by
        apply pt_ext <;> simp only [px_pt, py_pt, px_add, py_add] <;> ring
      map_smul' := fun t p => by
        apply pt_ext <;> simp only [px_pt, py_pt, px_smul, py_smul, RingHom.id_apply] <;> ring }
  let lin : Plane ≃ₗ[ℝ] Plane :=
    { f with
      invFun := g
      left_inv := fun p => by
        apply pt_ext <;> simp only [f, g, LinearMap.coe_mk, AddHom.coe_mk, px_pt, py_pt]
        · field_simp; linear_combination px p * hunit
        · field_simp; linear_combination py p * hunit
      right_inv := fun q => by
        apply pt_ext <;> simp only [f, g, LinearMap.coe_mk, AddHom.coe_mk, px_pt, py_pt]
        · field_simp; linear_combination px q * hunit
        · field_simp
          linear_combination py q * hunit }
  let Φ : Plane ≃ᵃ[ℝ] Plane :=
    { toFun := fun p => lin (p - u)
      invFun := fun q => lin.symm q + u
      left_inv := fun p => by simp
      right_inv := fun q => by simp
      linear := lin
      map_vadd' := fun p x => by
        change lin (x + p - u) = lin x + lin (p - u)
        rw [show x + p - u = x + (p - u) by abel, map_add] }
  refine ⟨Φ, hd, ?_, ?_, ?_⟩
  · intro p q
    have hsq : dist (Φ p) (Φ q) ^ 2 = (dist p q / d) ^ 2 := by
      have hdiff : Φ p - Φ q = f (p - q) := by
        change f (p - u) - f (q - u) = f (p - q); rw [← map_sub]; congr 1
        abel
      rw [dist_eq_norm, hdiff, nsq_eq, div_pow, dsq_eq]
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, px_pt, py_pt, px_sub, py_sub]; field_simp
      linear_combination ((px p - px q) ^ 2 + (py p - py q) ^ 2) * hunit
    have hnn : 0 ≤ dist p q / d := by positivity
    nlinarith [dist_nonneg (x := Φ p) (y := Φ q)]
  · change f (u - u) = pt 0 0; rw [sub_self, map_zero]
    apply pt_ext <;> rfl
  · change f (v - u) = pt 1 0; apply pt_ext
    · simp only [f, LinearMap.coe_mk, AddHom.coe_mk, px_pt, px_sub, py_sub, cx, cy]; field_simp
      rw [dsq_eq]; ring
    · simp only [f, LinearMap.coe_mk, AddHom.coe_mk, py_pt, px_sub, py_sub, cx, cy]; ring
private lemma diam_sim (Φ : Plane ≃ᵃ[ℝ] Plane) {s : ℝ} (hs : 0 < s)
    (hdist : ∀ p q, dist (Φ p) (Φ q) = s * dist p q) (S : Set Plane) :
    Metric.diam (Φ '' S) = s * Metric.diam S := by
  by_cases hne : S.Nonempty
  · by_cases hbdd : Bornology.IsBounded S
    · have hbdd' : Bornology.IsBounded (Φ '' S) := by
        rw [Metric.isBounded_iff] at hbdd ⊢
        obtain ⟨C, hC⟩ := hbdd
        refine ⟨s * max C 0, ?_⟩
        rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩; rw [hdist]
        exact mul_le_mul_of_nonneg_left (le_trans (hC hp hq) (le_max_left _ _)) hs.le
      apply le_antisymm
      · refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
        rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩; rw [hdist]
        exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hbdd hp hq) hs.le
      · have hle : Metric.diam S ≤ Metric.diam (Φ '' S) / s := by
          refine Metric.diam_le_of_forall_dist_le (by positivity) fun p hp q hq => ?_
          rw [le_div_iff₀ hs, mul_comm, ← hdist]
          exact Metric.dist_le_diam_of_mem hbdd' ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
        rwa [le_div_iff₀ hs, mul_comm] at hle
    · have hbdd' : ¬ Bornology.IsBounded (Φ '' S) := by
        intro hb; apply hbdd; rw [Metric.isBounded_iff] at hb ⊢
        obtain ⟨C, hC⟩ := hb
        refine ⟨C / s, fun {p} hp {q} hq => ?_⟩
        rw [le_div_iff₀ hs, mul_comm, ← hdist]; exact hC ⟨_, hp, rfl⟩ ⟨_, hq, rfl⟩
      rw [Metric.diam_eq_zero_of_unbounded hbdd, Metric.diam_eq_zero_of_unbounded hbdd', mul_zero]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Metric.diam_empty, mul_zero]
private lemma pullback_sim (Φ : Plane ≃ᵃ[ℝ] Plane) {s : ℝ} (hs : 0 < s)
    (hdist : ∀ p q, dist (Φ p) (Φ q) = s * dist p q) {P : Set Plane} {m : ℕ} {r : ℝ}
    (h : HasEquidiameterTriangulationOfDiam (Φ '' P) m r) :
    HasEquidiameterTriangulationOfDiam P m (r / s) := by
  let Ψ := Φ.symm
  have hΨdist : ∀ x y, dist (Ψ x) (Ψ y) = (1 / s) * dist x y := by
    intro x y
    have := hdist (Ψ x) (Ψ y); have hx : Φ (Ψ x) = x := Φ.apply_symm_apply x
    have hy : Φ (Ψ y) = y := Φ.apply_symm_apply y; rw [hx, hy] at this; field_simp; linarith
  let hhomeo : Homeomorph Plane Plane :=
    { toEquiv := Ψ.toEquiv
      continuous_toFun := AffineMap.continuous_of_finiteDimensional Ψ.toAffineMap
      continuous_invFun := AffineMap.continuous_of_finiteDimensional Φ.toAffineMap }
  rcases h with ⟨hr, T, hnd, hpw, hunion, hdiam⟩
  refine ⟨by positivity, fun i => Ψ '' T i, ?_, ?_, ?_, ?_⟩
  · intro i
    rcases hnd i with ⟨a, b, c, hnc, hTi⟩
    dsimp only; rw [hTi]; refine ⟨Ψ a, Ψ b, Ψ c, ?_, ?_⟩
    · rw [nt_c] at hnc ⊢
      intro hcr; apply hnc
      rcases h12 : (show Ψ b - Ψ a = 0 ∨ ∃ t : ℝ, Ψ c - Ψ a = t • (Ψ b - Ψ a) by
        by_cases hba : Ψ b = Ψ a
        · exact Or.inl (sub_eq_zero.mpr hba)
        · right
          have hne : px (Ψ b) - px (Ψ a) ≠ 0 ∨ py (Ψ b) - py (Ψ a) ≠ 0 := by
            by_cases hx : px (Ψ b) - px (Ψ a) = 0
            · right; intro hy; exact hba (pt_ext (by linarith) (by linarith))
            · exact Or.inl hx
          unfold cross at hcr
          rcases hne with hx | hy
          · refine ⟨(px (Ψ c) - px (Ψ a)) / (px (Ψ b) - px (Ψ a)), pt_ext ?_ ?_⟩
            · simp only [px_sub, px_smul]; field_simp
            · simp only [py_sub, py_smul]; field_simp; linarith
          · refine ⟨(py (Ψ c) - py (Ψ a)) / (py (Ψ b) - py (Ψ a)), pt_ext ?_ ?_⟩
            · simp only [px_sub, px_smul]; field_simp; linarith
            · simp only [py_sub, py_smul]; field_simp) with hzero | ⟨t, ht⟩
      · have hba : b = a := by
          have : Ψ b = Ψ a := sub_eq_zero.mp hzero; simpa [Ψ] using congrArg Φ this
        rw [hba]; unfold cross; ring
      · have hca : c - a = t • (b - a) := by
          have h1 : Φ.linear (Ψ c - Ψ a) = Φ (Ψ c) - Φ (Ψ a) :=
            Φ.toAffineMap.linearMap_vsub (Ψ c) (Ψ a)
          have h2 : Φ.linear (Ψ b - Ψ a) = Φ (Ψ b) - Φ (Ψ a) :=
            Φ.toAffineMap.linearMap_vsub (Ψ b) (Ψ a)
          simp only [Ψ, AffineEquiv.apply_symm_apply] at h1 h2; rw [← h1, ht, map_smul, h2]
        have hx : px c - px a = t * (px b - px a) := congrArg px hca
        have hy : py c - py a = t * (py b - py a) := congrArg py hca
        unfold cross; rw [hx, hy]; ring
    · rw [← AffineEquiv.coe_toAffineMap, (Ψ.toAffineMap).image_convexHull]
      congr 1; ext z; simp only [AffineEquiv.coe_toAffineMap, Set.mem_image,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨w, rfl | rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨a, Or.inl rfl, rfl⟩
        · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨c, Or.inr (Or.inr rfl), rfl⟩
  · intro i j hij
    have hcoe : ∀ S : Set Plane, (hhomeo : Plane → Plane) '' S = Ψ '' S := fun S =>
      Set.image_congr fun x _ => (rfl : Ψ.toEquiv x = Ψ x)
    have hi : interior (Ψ '' T i) = Ψ '' interior (T i) := by
      rw [← hcoe, ← hcoe]; exact (hhomeo.image_interior (T i)).symm
    have hj : interior (Ψ '' T j) = Ψ '' interior (T j) := by
      rw [← hcoe, ← hcoe]; exact (hhomeo.image_interior (T j)).symm
    rw [hi, hj]; exact Set.disjoint_image_of_injective Ψ.injective (hpw hij)
  · rw [← Set.image_iUnion, hunion]; ext x; simp [Ψ]
  · intro i; rw [diam_sim Ψ (by positivity) hΨdist, hdiam i]; ring
private lemma ngon_img (Φ : Plane ≃ᵃ[ℝ] Plane) {n : ℕ} {P : Set Plane}
    (hP : IsConvexNGon n P) : IsConvexNGon n (Φ '' P) := by
  classical
  rcases hP with ⟨V, hcard, hext, rfl⟩
  refine ⟨V.image Φ, Finset.card_image_of_injective V Φ.injective ▸ hcard, ?_, ?_⟩
  · intro w hw hmem
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    apply hext v hv
    have herase : ((V.image Φ).erase (Φ v) : Set Plane) = Φ '' (V.erase v : Set Plane) := by
      rw [← Finset.image_erase Φ.injective, Finset.coe_image]
    have hch : convexHull ℝ (Φ '' (V.erase v : Set Plane)) =
      Φ '' convexHull ℝ (V.erase v : Set Plane) :=
      (AffineMap.image_convexHull Φ.toAffineMap _).symm
    rw [herase, hch] at hmem
    obtain ⟨z, hz, hzv⟩ := hmem; exact Φ.injective hzv ▸ hz
  · rw [Finset.coe_image]; exact AffineMap.image_convexHull Φ.toAffineMap _

/-! ### Module 2: Prescribed-diameter triangle dissection and homothetic barycentric grid -/
private lemma ldist_eq {o p q : Plane} {r : ℝ}
    (hp : dist o p < r) (hq : r < dist o q) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ dist o (lerp p q t) = r := by
  have hcont : Continuous (fun t : ℝ => dist o (lerp p q t)) := by
    unfold lerp
    fun_prop
  have hmem : r ∈ Set.Icc (dist o (lerp p q 0)) (dist o (lerp p q 1)) := by
    rw [lp0, lp1]; exact ⟨hp.le, hq.le⟩
  obtain ⟨t, ⟨ht0, ht1⟩, htr⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    hcont.continuousOn hmem
  refine ⟨t, lt_of_le_of_ne ht0 ?_, lt_of_le_of_ne ht1 ?_, htr⟩
  · rintro rfl; dsimp only at htr; rw [lp0] at htr; linarith
  · rintro rfl; dsimp only at htr; rw [lp1] at htr; linarith
private lemma dist_sq_lerp_lerp (a b c : Plane) (s t : ℝ) :
    dist (lerp a b s) (lerp a c t) ^ 2 =
      s ^ 2 * dist a b ^ 2 + t ^ 2 * dist a c ^ 2 -
      s * t * (dist a b ^ 2 + dist a c ^ 2 - dist b c ^ 2) := by
  simp only [dsq_eq, lerp, px_add, py_add, px_smul, py_smul]; ring
private lemma cut_tri_mid {a b c : Plane} (hnd : cross a b c ≠ 0) :
    ∃ L : List (Plane × Plane × Plane),
      L.length = 4 ∧ TriCut (tri a b c) (Metric.diam (tri a b c) / 2) L := by
  let d := Metric.diam (tri a b c)
  have hab_pos : 0 < dist a b := dist_pos.mpr fun e => hnd (by subst e; unfold cross; ring)
  have hd_pos : 0 < d :=
    lt_of_lt_of_le hab_pos (by dsimp only [d]; rw [dm_tr]; exact le_max_left _ _)
  let mab := lerp a b (1 / 2); let mac := lerp a c (1 / 2); let mbc := lerp b c (1 / 2)
  have hsym (p q : Plane) : lerp p q (1 / 2) = lerp q p (1 / 2) := by
    apply pt_ext <;> simp only [lerp, px_add, py_add, px_smul, py_smul] <;> ring
  have hd_eq : d = max (dist a b) (max (dist b c) (dist c a)) := dm_tr a b c
  have hmid_dist : ∀ u v w : Plane,
      dist (lerp u v (1 / 2)) (lerp u w (1 / 2)) = dist v w / 2 := by
    intro u v w
    have hdiff : lerp u v (1 / 2) - lerp u w (1 / 2) = (1 / 2 : ℝ) • (v - w) := by
      unfold lerp; module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by norm_num), dist_eq_norm]; ring
  have hmax3_half : ∀ x y z : ℝ, max (x / 2) (max (y / 2) (z / 2)) = max x (max y z) / 2 := by
    intro x y z
    have h2 : ∀ u v : ℝ, max (u / 2) (v / 2) = max u v / 2 := fun u v => by
      rcases le_total u v with h | h
      · rw [max_eq_right h, max_eq_right (by linarith)]
      · rw [max_eq_left h, max_eq_left (by linarith)]
    rw [h2 y z, h2 x (max y z)]
  have hd1 : Metric.diam (tri a mab mac) = d / 2 := by
    rw [dm_tr, show dist a mab = dist a b / 2 by
        rw [dl_l a b (by norm_num)]; ring,
      show dist mab mac = dist b c / 2 from hmid_dist a b c,
      show dist mac a = dist c a / 2 by
        rw [dist_comm, dl_l a c (by norm_num), dist_comm]; ring,
      hd_eq, hmax3_half]
  have hd2 : Metric.diam (tri mab b mbc) = d / 2 := by
    have hba : mab = lerp b a (1 / 2) := hsym a b
    rw [dm_tr, show dist mab b = dist a b / 2 by
        rw [dl_r a b (by norm_num)]; ring,
      show dist b mbc = dist b c / 2 by
        rw [dl_l b c (by norm_num)]; ring,
      show dist mbc mab = dist c a / 2 by
        rw [hba, hmid_dist b c a], hd_eq, hmax3_half]
  have hd3 : Metric.diam (tri mac mbc c) = d / 2 := by
    have hca : mac = lerp c a (1 / 2) := hsym a c
    have hcb : mbc = lerp c b (1 / 2) := hsym b c
    rw [dm_tr, show dist mac mbc = dist a b / 2 by rw [hca, hcb, hmid_dist c a b],
      show dist mbc c = dist b c / 2 by rw [dl_r b c (by norm_num)]; ring,
      show dist c mac = dist c a / 2 by
        rw [dist_comm, dl_r a c (by norm_num), dist_comm]; ring, hd_eq, hmax3_half]
  have hd4 : Metric.diam (tri mbc mac mab) = d / 2 := by
    have hba : mab = lerp b a (1 / 2) := hsym a b
    have hca : mac = lerp c a (1 / 2) := hsym a c
    have hcb : mbc = lerp c b (1 / 2) := hsym b c
    rw [dm_tr, show dist mbc mac = dist a b / 2 by
        rw [dist_comm, hca, hcb, hmid_dist c a b],
      show dist mac mab = dist b c / 2 by rw [dist_comm, hmid_dist a b c],
      show dist mab mbc = dist c a / 2 by rw [dist_comm, hba, hmid_dist b c a],
      hd_eq, hmax3_half]
  have hc1 : cross a mab mac ≠ 0 := by
    have : cross a mab mac = (1 / 4 : ℝ) * cross a b c := by
      simp only [mab, mac, lerp, cross, px_add, py_add, px_smul, py_smul]; ring
    rw [this]; exact mul_ne_zero (by norm_num) hnd
  have hc2 : cross mab b mbc ≠ 0 := by
    have : cross mab b mbc = (1 / 4 : ℝ) * cross a b c := by
      simp only [mab, mbc, lerp, cross, px_add, py_add, px_smul, py_smul]; ring
    rw [this]; exact mul_ne_zero (by norm_num) hnd
  have hc3 : cross mac mbc c ≠ 0 := by
    have : cross mac mbc c = (1 / 4 : ℝ) * cross a b c := by
      simp only [mac, mbc, lerp, cross, px_add, py_add, px_smul, py_smul]; ring
    rw [this]; exact mul_ne_zero (by norm_num) hnd
  have hc4 : cross mbc mac mab ≠ 0 := by
    have : cross mbc mac mab = (1 / 4 : ℝ) * cross a b c := by
      simp only [mab, mac, mbc, lerp, cross, px_add, py_add, px_smul, py_smul]; ring
    rw [this]; exact mul_ne_zero (by norm_num) hnd
  refine ⟨[(a, mab, mac), (mab, b, mbc), (mac, mbc, c), (mbc, mac, mab)], rfl,
    by positivity, ?_, ?_, ?_, ?_⟩
  · rintro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  · rintro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  · have hcheck : ∀ (t₁ t₂ : Plane × Plane × Plane) (u v : Plane),
        cross t₁.1 t₁.2.1 t₁.2.2 ≠ 0 → cross t₂.1 t₂.2.1 t₂.2.2 ≠ 0 → u ≠ v →
        (0 ≤ cross u v t₁.1 ∧ 0 ≤ cross u v t₁.2.1 ∧ 0 ≤ cross u v t₁.2.2 ∧
         cross u v t₂.1 ≤ 0 ∧ cross u v t₂.2.1 ≤ 0 ∧ cross u v t₂.2.2 ≤ 0 ∨
         cross u v t₁.1 ≤ 0 ∧ cross u v t₁.2.1 ≤ 0 ∧ cross u v t₁.2.2 ≤ 0 ∧
         0 ≤ cross u v t₂.1 ∧ 0 ≤ cross u v t₂.2.1 ∧ 0 ≤ cross u v t₂.2.2) →
        Disjoint (interior (tri t₁.1 t₁.2.1 t₁.2.2)) (interior (tri t₂.1 t₂.2.1 t₂.2.2)) := by
      rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ u v h1 h2 huv
        (⟨p1, p2, p3, q1, q2, q3⟩ | ⟨p1, p2, p3, q1, q2, q3⟩)
      · exact dj_sp h1 huv p1 p2 p3 q1 q2 q3
      · exact (dj_sp h2 huv q1 q2 q3 p1 p2 p3).symm
    have hne1 : mab ≠ mac := fun e => hc1 (by rw [e]; unfold cross; ring)
    have hne2 : mab ≠ mbc := fun e => hc2 (by rw [e]; unfold cross; ring)
    have hne3 : mac ≠ mbc := fun e => hc3 (by rw [e]; unfold cross; ring)
    have c1a : cross mab mac a = (1 / 4 : ℝ) * cross a b c := by
      simp only [mab, mac, lerp, cross, px_add, py_add, px_smul, py_smul]; ring
    have c1b : cross mab mac b = -(1 / 4 : ℝ) * cross a b c := by
      simp only [mab, mac, lerp, cross, px_add, py_add, px_smul, py_smul]; ring
    have c1c : cross mab mac c = -(1 / 4 : ℝ) * cross a b c := by
      simp only [mab, mac, lerp, cross, px_add, py_add, px_smul, py_smul]; ring
    have c1m : cross mab mac mbc = -(1 / 4 : ℝ) * cross a b c := by
      simp only [mab, mac, mbc, lerp, cross, px_add, py_add, px_smul, py_smul]; ring
    have c2b : cross mbc mab b = (1 / 4 : ℝ) * cross a b c := by
      simp only [mab, mbc, lerp, cross, px_add, py_add, px_smul, py_smul]; ring
    have c2c : cross mbc mab c = -(1 / 4 : ℝ) * cross a b c := by
      simp only [mab, mbc, lerp, cross, px_add, py_add, px_smul, py_smul]; ring
    have c2m : cross mbc mab mac = -(1 / 4 : ℝ) * cross a b c := by
      simp only [mab, mac, mbc, lerp, cross, px_add, py_add, px_smul, py_smul]; ring
    have c3c : cross mac mbc c = (1 / 4 : ℝ) * cross a b c := by
      simp only [mac, mbc, lerp, cross, px_add, py_add, px_smul, py_smul]; ring
    have c3m : cross mac mbc mab = -(1 / 4 : ℝ) * cross a b c := by
      simp only [mab, mac, mbc, lerp, cross, px_add, py_add, px_smul, py_smul]; ring
    have cz : ∀ x y : Plane, cross x y x = 0 ∧ cross x y y = 0 := fun x y => by
      unfold cross; exact ⟨by ring, by ring⟩
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_
      (List.Pairwise.cons ?_ (List.pairwise_singleton _ _)))
    · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · refine hcheck _ _ mab mac hc1 hc2 hne1 ?_
        rcases lt_or_gt_of_ne hnd with hn | hp
        · exact Or.inr ⟨by linarith, (cz _ _).1.le, (cz _ _).2.le,
            (cz _ _).1.ge, by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, (cz _ _).1.ge, (cz _ _).2.ge,
            (cz _ _).1.le, by linarith, by linarith⟩
      · refine hcheck _ _ mab mac hc1 hc3 hne1 ?_
        rcases lt_or_gt_of_ne hnd with hn | hp
        · exact Or.inr ⟨by linarith, (cz _ _).1.le, (cz _ _).2.le,
            (cz _ _).2.ge, by linarith, by linarith⟩
        · exact Or.inl ⟨by linarith, (cz _ _).1.ge, (cz _ _).2.ge,
            (cz _ _).2.le, by linarith, by linarith⟩
      · refine hcheck _ _ mab mac hc1 hc4 hne1 ?_
        rcases lt_or_gt_of_ne hnd with hn | hp
        · exact Or.inr ⟨by linarith, (cz _ _).1.le, (cz _ _).2.le,
            by linarith, (cz _ _).2.ge, (cz _ _).1.ge⟩
        · exact Or.inl ⟨by linarith, (cz _ _).1.ge, (cz _ _).2.ge,
            by linarith, (cz _ _).2.le, (cz _ _).1.le⟩
    · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · refine hcheck _ _ mbc mab hc2 hc3 hne2.symm ?_
        rcases lt_or_gt_of_ne hnd with hn | hp
        · exact Or.inr ⟨(cz _ _).2.le, by linarith, (cz _ _).1.le,
            by linarith, (cz _ _).1.ge, by linarith⟩
        · exact Or.inl ⟨(cz _ _).2.ge, by linarith, (cz _ _).1.ge,
            by linarith, (cz _ _).1.le, by linarith⟩
      · refine hcheck _ _ mbc mab hc2 hc4 hne2.symm ?_
        rcases lt_or_gt_of_ne hnd with hn | hp
        · exact Or.inr ⟨(cz _ _).2.le, by linarith, (cz _ _).1.le,
            (cz _ _).1.ge, by linarith, (cz _ _).2.ge⟩
        · exact Or.inl ⟨(cz _ _).2.ge, by linarith, (cz _ _).1.ge,
            (cz _ _).1.le, by linarith, (cz _ _).2.le⟩
    · intro t ht; rw [List.mem_singleton.mp ht]; refine hcheck _ _ mac mbc hc3 hc4 hne3 ?_
      rcases lt_or_gt_of_ne hnd with hn | hp
      · exact Or.inr ⟨(cz _ _).1.le, (cz _ _).2.le, by linarith,
          (cz _ _).2.ge, (cz _ _).1.ge, by linarith⟩
      · exact Or.inl ⟨(cz _ _).1.ge, (cz _ _).2.ge, by linarith,
          (cz _ _).2.le, (cz _ _).1.le, by linarith⟩
  · apply Set.Subset.antisymm
    · have ha : a ∈ tri a b c := ct0
      have hb : b ∈ tri a b c := ct1
      have hc : c ∈ tri a b c := ct2
      have hmab : mab ∈ tri a b c := convex_convexHull ℝ _ ha hb
        (by norm_num) (by norm_num) (by norm_num)
      have hmac : mac ∈ tri a b c := convex_convexHull ℝ _ ha hc
        (by norm_num) (by norm_num) (by norm_num)
      have hmbc : mbc ∈ tri a b c := convex_convexHull ℝ _ hb hc
        (by norm_num) (by norm_num) (by norm_num)
      refine Set.iUnion₂_subset ?_
      rintro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;>
        exact convexHull_min (by rintro x (rfl | rfl | rfl) <;> assumption) (convex_convexHull ℝ _)
    · intro q hq
      obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩ := (mem_tri a b c q).mp hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_iUnion]
      by_cases h0 : 1 / 2 ≤ w₀
      · refine ⟨(a, mab, mac), Or.inl rfl, (mem_tri a mab mac _).mpr
          ⟨2 * w₀ - 1, 2 * w₁, 2 * w₂, by linarith, by linarith, by linarith, by linarith, ?_⟩⟩
        rw [show w₀ = 1 - w₁ - w₂ by linarith]; simp only [mab, mac, lerp]; module
      · by_cases h1 : 1 / 2 ≤ w₁
        · refine ⟨(mab, b, mbc), Or.inr (Or.inl rfl), (mem_tri mab b mbc _).mpr
            ⟨2 * w₀, 2 * w₁ - 1, 2 * w₂, by linarith, by linarith, by linarith, by linarith, ?_⟩⟩
          rw [show w₀ = 1 - w₁ - w₂ by linarith]; simp only [mab, mbc, lerp]; module
        · by_cases h2 : 1 / 2 ≤ w₂
          · refine ⟨(mac, mbc, c), Or.inr (Or.inr (Or.inl rfl)),
              (mem_tri mac mbc c _).mpr
                ⟨2 * w₀, 2 * w₁, 2 * w₂ - 1, by linarith, by linarith, by linarith,
                  by linarith, ?_⟩⟩
            rw [show w₀ = 1 - w₁ - w₂ by linarith]; simp only [mac, mbc, lerp]; module
          · refine ⟨(mbc, mac, mab), Or.inr (Or.inr (Or.inr rfl)),
              (mem_tri mbc mac mab _).mpr
                ⟨1 - 2 * w₀, 1 - 2 * w₁, 1 - 2 * w₂, by linarith, by linarith, by linarith,
                  by linarith, ?_⟩⟩
            rw [show w₀ = 1 - w₁ - w₂ by linarith]; simp only [mab, mac, mbc, lerp]; module
private lemma cut_tri_1eq {a b c : Plane} {r : ℝ} (hnd : cross a b c ≠ 0) (hr : 0 < r)
    (hbc : dist b c < 2 * r) (hab : dist a b = r) (hca : dist c a ≤ r) :
    ∃ L : List (Plane × Plane × Plane),
      1 ≤ L.length ∧ L.length ≤ 2 ∧ TriCut (tri a b c) r L := by
  by_cases hle : dist b c ≤ r
  · refine ⟨[(a, b, c)], le_rfl, by norm_num, TriCut.single hr hnd ?_⟩
    rw [dm_tr, hab, max_eq_left (max_le hle hca)]
  · have hgt : r < dist b c := lt_of_not_ge hle
    let t : ℝ := r / dist b c; have ht0 : 0 < t := div_pos hr (lt_trans hr hgt)
    have ht1 : t < 1 := (div_lt_one (lt_trans hr hgt)).mpr hgt; let s := lerp c b t
    have hcb_nd : cross c b a ≠ 0 := by
      have : cross c b a = -cross a b c := by unfold cross; ring
      rw [this]; exact neg_ne_zero.mpr hnd
    obtain ⟨h1, h2, hdisj, hunion⟩ := sp_t hcb_nd ht0 ht1
    have hds_c : dist c s = r := by
      rw [dl_l c b ht0.le, dist_comm c b]; exact div_mul_cancel₀ r (lt_trans hr hgt).ne'
    have hds_b : dist s b = dist b c - r := by
      rw [dl_r c b ht1.le, dist_comm c b]
      have hne : dist b c ≠ 0 := (lt_trans hr hgt).ne'; simp only [t]; field_simp
    have hds_a : dist a s ≤ r := by
      have := dlp_m a c b ht0.le ht1.le
      rw [dist_comm a c, hab] at this; exact le_trans this (max_le hca le_rfl)
    have hd1 : Metric.diam (tri c s a) = r := by
      rw [dm_tr, hds_c, dist_comm s a, dist_comm a c]; exact max_eq_left (max_le hds_a hca)
    have hd2 : Metric.diam (tri s b a) = r := by
      rw [dm_tr, hds_b, dist_comm b a, hab]
      refine le_antisymm (max_le (by linarith) (max_le le_rfl hds_a))
        (le_trans (le_max_left _ _) (le_max_right _ _))
    have hcomb := (TriCut.single hr h1 hd1).append (TriCut.single hr h2 hd2) hdisj
    have hperm : tri c b a = tri a b c := by rw [tr_01, tr_cy]
    refine ⟨_, by simp, by simp, hcomb.cg_s (hunion.trans hperm)⟩
private lemma cut_c1 {a b c : Plane} {r : ℝ} (hnd : cross a b c ≠ 0) (hr : 0 < r)
    (hrle : r ≤ dist a b) (hab2 : dist a b < 2 * r) (hac : dist a c ≤ r) (hbc : dist b c ≤ r) :
    ∃ L : List (Plane × Plane × Plane),
      1 ≤ L.length ∧ L.length ≤ 3 ∧ TriCut (tri a b c) r L := by
  by_cases heq : dist a b = r
  · refine ⟨[(a, b, c)], le_rfl, by norm_num, TriCut.single hr hnd ?_⟩
    rw [dm_tr, heq, dist_comm c a]; exact max_eq_left (max_le hbc hac)
  · have hgt : r < dist a b := lt_of_le_of_ne hrle (Ne.symm heq)
    by_cases hac_eq : dist a c = r
    · have hnd' : cross c a b ≠ 0 := by rwa [← cr_cyc c a b]
      obtain ⟨L, hl1, hl2, hL⟩ := cut_tri_1eq hnd' hr hab2
        (by rw [dist_comm]; exact hac_eq) hbc
      exact ⟨L, hl1, le_trans hl2 (by norm_num), hL.cg_s (tr_cy c a b).symm⟩
    · by_cases hbc_eq : dist b c = r
      · have hnd' : cross c b a ≠ 0 := by
          have : cross c b a = -cross a b c := by unfold cross; ring
          rw [this]; exact neg_ne_zero.mpr hnd
        obtain ⟨L, hl1, hl2, hL⟩ := cut_tri_1eq hnd' hr
          (by rwa [dist_comm]) (by rw [dist_comm]; exact hbc_eq) hac
        have hperm : tri c b a = tri a b c := by rw [tr_01, tr_cy]
        exact ⟨L, hl1, le_trans hl2 (by norm_num), hL.cg_s hperm⟩
      · have hac_lt : dist a c < r := lt_of_le_of_ne hac hac_eq
        have hbc_lt : dist b c < r := lt_of_le_of_ne hbc hbc_eq
        obtain ⟨tq, htq0, htq1, hbq⟩ := ldist_eq hbc_lt
          (by rw [dist_comm]; exact hgt)
        let q := lerp c a tq
        have hca_nd : cross c a b ≠ 0 := by rwa [← cr_cyc c a b]
        obtain ⟨hcq1, hcq2, hdisjq, hunionq⟩ := sp_t hca_nd htq0 htq1
        have hd1 : Metric.diam (tri c q b) = r := by
          have hcq : dist c q ≤ r := by
            rw [dl_l c a htq0.le, dist_comm c a]
            nlinarith [dist_nonneg (x := a) (y := c)]
          rw [dm_tr, dist_comm q b, hbq]
          refine le_antisymm (max_le hcq (max_le le_rfl hbc))
            (le_trans (le_max_left _ _) (le_max_right _ _))
        let tp : ℝ := r / dist a b; have htp0 : 0 < tp := div_pos hr (lt_trans hr hgt)
        have htp1 : tp < 1 := (div_lt_one (lt_trans hr hgt)).mpr hgt; let p := lerp a b tp
        have habq_nd : cross a b q ≠ 0 := by rwa [cr_cyc q a b]
        obtain ⟨hcp1, hcp2, hdisjp, hunionp⟩ := sp_t habq_nd htp0 htp1
        have hap : dist a p = r := by
          rw [dl_l a b htp0.le]; exact div_mul_cancel₀ r (lt_trans hr hgt).ne'
        have hpb : dist p b = dist a b - r := by
          have hne : dist a b ≠ 0 := (lt_trans hr hgt).ne'
          rw [dl_r a b htp1.le]; simp only [tp]; field_simp
        have hpq : dist p q ≤ r := by
          have hpc : dist p c ≤ r := by
            have := dlp_m c a b htp0.le htp1.le
            rw [dist_comm c p, dist_comm c a, dist_comm c b] at this
            exact le_trans this (max_le hac hbc)
          exact le_trans (dlp_m p c a htq0.le htq1.le)
            (max_le hpc (by rw [dist_comm]; exact hap.le))
        have hqa : dist q a ≤ r := by
          rw [dl_r c a htq1.le, dist_comm c a]
          nlinarith [dist_nonneg (x := a) (y := c)]
        have hd2 : Metric.diam (tri a p q) = r := by
          rw [dm_tr, hap]; exact max_eq_left (max_le hpq hqa)
        have hd3 : Metric.diam (tri p b q) = r := by
          rw [dm_tr, hpb, hbq, dist_comm q p]
          refine le_antisymm (max_le (by linarith) (max_le le_rfl hpq))
            (le_trans (le_max_left _ _) (le_max_right _ _))
        have hsub23 := ((TriCut.single hr hcp1 hd2).append
          (TriCut.single hr hcp2 hd3) hdisjp).cg_s
            (hunionp.trans (tr_cy q a b))
        have hall := ((TriCut.single hr hcq1 hd1).append hsub23 hdisjq).cg_s
          (hunionq.trans (tr_cy c a b).symm)
        exact ⟨_, by simp, by simp, hall⟩
private lemma cut_c2 {a b c : Plane} {r : ℝ} (hnd : cross a b c ≠ 0) (hr : 0 < r)
    (hab : r < dist a b) (hab2 : dist a b < 2 * r)
    (hac : r < dist a c) (hac_le : dist a c ≤ dist a b) (hbc : dist b c ≤ r) :
    ∃ L : List (Plane × Plane × Plane),
      1 ≤ L.length ∧ L.length ≤ 7 ∧ TriCut (tri a b c) r L := by
  have hab_pos : 0 < dist a b := lt_trans hr hab; have hac_pos : 0 < dist a c := lt_trans hr hac
  have hcos : dist a b * dist a c < dist a b ^ 2 + dist a c ^ 2 - dist b c ^ 2 := by
    have : dist b c ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [dist_nonneg (x := b) (y := c)]) hbc
    nlinarith [sq_nonneg (dist a b - dist a c)]
  let sp : ℝ := r / dist a b; let sq_t : ℝ := r / dist a c
  have hsp0 : 0 < sp := div_pos hr hab_pos; have hsp1 : sp < 1 := (div_lt_one hab_pos).mpr hab
  have hsq0 : 0 < sq_t := div_pos hr hac_pos; have hsq1 : sq_t < 1 := (div_lt_one hac_pos).mpr hac
  let p := lerp a b sp; let q := lerp a c sq_t
  have hap : dist a p = r := by rw [dl_l a b hsp0.le]; exact div_mul_cancel₀ r hab_pos.ne'
  have hpb : dist p b = dist a b - r := by
    have := hab_pos.ne'; rw [dl_r a b hsp1.le]; simp only [sp]; field_simp
  have haq : dist a q = r := by rw [dl_l a c hsq0.le]; exact div_mul_cancel₀ r hac_pos.ne'
  have hqc : dist q c = dist a c - r := by
    have := hac_pos.ne'; rw [dl_r a c hsq1.le]; simp only [sq_t]; field_simp
  have hpq_le : ∀ t : ℝ, 0 < t → t ≤ sq_t → dist p (lerp a c t) ≤ r := by
    intro t ht0 htle
    have htr : t * dist a c ≤ r := by
      calc t * dist a c ≤ sq_t * dist a c := mul_le_mul_of_nonneg_right htle hac_pos.le
        _ = r := div_mul_cancel₀ r hac_pos.ne'
    have hdsq : dist p (lerp a c t) ^ 2 ≤ r ^ 2 := by
      rw [dist_sq_lerp_lerp]
      have h1 : sp * dist a b = r := div_mul_cancel₀ r hab_pos.ne'
      have h2 : sp ^ 2 * dist a b ^ 2 = r ^ 2 := by linear_combination (sp * dist a b + r) * h1
      have h3 : sp * t * (dist a b * dist a c) <
          sp * t * (dist a b ^ 2 + dist a c ^ 2 - dist b c ^ 2) :=
        mul_lt_mul_of_pos_left hcos (mul_pos hsp0 ht0)
      have h4 : sp * t * (dist a b * dist a c) = r * (t * dist a c) := by
        calc sp * t * (dist a b * dist a c) = (sp * dist a b) * (t * dist a c) := by ring
          _ = r * (t * dist a c) := by rw [h1]
      linarith [show t ^ 2 * dist a c ^ 2 ≤ r * (t * dist a c) by
        rw [← mul_pow, sq]; exact mul_le_mul_of_nonneg_right htr (mul_pos ht0 hac_pos).le]
    exact (sq_le_sq₀ dist_nonneg hr.le).mp hdsq
  have hbq_max : dist b q < 2 * r := by
    have := dlp_m b a c hsq0.le hsq1.le
    rw [dist_comm b a] at this; exact lt_of_le_of_lt this (max_lt hab2 (by linarith))
  by_cases hbq : r ≤ dist b q
  · have hac_nd : cross a c b ≠ 0 := by rw [cs12]; exact neg_ne_zero.mpr hnd
    obtain ⟨hc1, hc2, hdisj1, hunion1⟩ := sp_t hac_nd hsq0 hsq1
    obtain ⟨L2, hL2a, hL2b, hL2⟩ := cut_c1
      (show cross b q c ≠ 0 by rwa [← cr_cyc b q c])
      hr hbq hbq_max hbc (by linarith)
    have habq_nd : cross a b q ≠ 0 := by rw [cs12]; exact neg_ne_zero.mpr hc1
    obtain ⟨hc3, hc4, hdisj3, hunion3⟩ := sp_t habq_nd hsp0 hsp1
    have hd_apq : Metric.diam (tri a p q) = r := by
      rw [dm_tr, hap, dist_comm q a, haq]
      exact max_eq_left (max_le (hpq_le sq_t hsq0 le_rfl) le_rfl)
    obtain ⟨L1, hL1a, hL1b, hL1⟩ := cut_c1
      (show cross b q p ≠ 0 by rwa [cr_cyc p b q])
      hr hbq hbq_max (by rw [dist_comm]; linarith)
      (by rw [dist_comm]; exact hpq_le sq_t hsq0 le_rfl)
    have hsub1 := ((TriCut.single hr hc3 hd_apq).append
      (hL1.cg_s (tr_cy p b q)) hdisj3).cg_s
        (hunion3.trans (tri_p12 a q b))
    have hall := (hsub1.append (hL2.cg_s (tr_cy b q c).symm)
      hdisj1).cg_s (hunion1.trans (tri_p12 a b c))
    exact ⟨_, by simp only [List.length_append, List.length_singleton]; omega,
      by simp only [List.length_append, List.length_singleton]; omega, hall⟩
  · have hbq_lt : dist b q < r := lt_of_not_ge hbq
    obtain ⟨u, hu0, hu1, hbx⟩ := ldist_eq hbq_lt (by rw [dist_comm]; exact hab)
    let tx : ℝ := (1 - u) * sq_t; have htx0 : 0 < tx := mul_pos (by linarith) hsq0
    have htx_lt : tx < sq_t := mul_lt_of_lt_one_left hsq0 (by linarith)
    have htx1 : tx < 1 := lt_trans htx_lt hsq1
    have hxeq : lerp q a u = lerp a c tx := by simp only [q, tx, lerp]; module
    let x := lerp a c tx; rw [hxeq] at hbx
    have hac_nd : cross a c b ≠ 0 := by rw [cs12]; exact neg_ne_zero.mpr hnd
    obtain ⟨hc1, hc2, hdisj1, hunion1⟩ := sp_t hac_nd htx0 htx1
    have hxc : dist x c < 2 * r := by
      rw [dl_r a c htx1.le]
      exact (mul_le_of_le_one_left dist_nonneg (by linarith)).trans_lt (hac_le.trans_lt hab2)
    obtain ⟨L2, hL2a, hL2b, hL2⟩ := cut_tri_1eq
      (show cross b x c ≠ 0 by rwa [← cr_cyc b x c])
      hr hxc hbx (by rw [dist_comm]; exact hbc)
    have habx_nd : cross a b x ≠ 0 := by rw [cs12]; exact neg_ne_zero.mpr hc1
    obtain ⟨hc3, hc4, hdisj3, hunion3⟩ := sp_t habx_nd hsp0 hsp1
    have hpx : dist p x ≤ r := hpq_le tx htx0 htx_lt.le
    have hax : dist a x ≤ r := by
      rw [dl_l a c htx0.le]
      calc tx * dist a c ≤ sq_t * dist a c := mul_le_mul_of_nonneg_right htx_lt.le hac_pos.le
        _ = r := div_mul_cancel₀ r hac_pos.ne'
    have hd_apx : Metric.diam (tri a p x) = r := by
      rw [dm_tr, hap, dist_comm x a]; exact max_eq_left (max_le hpx hax)
    have hd_pbx : Metric.diam (tri p b x) = r := by
      rw [dm_tr, hpb, hbx, dist_comm x p]
      refine le_antisymm (max_le (by linarith) (max_le le_rfl hpx))
        (le_trans (le_max_left _ _) (le_max_right _ _))
    have hsub1 := ((TriCut.single hr hc3 hd_apx).append
      (TriCut.single hr hc4 hd_pbx) hdisj3).cg_s
        (hunion3.trans (tri_p12 a x b))
    have hall := (hsub1.append (hL2.cg_s (tr_cy b x c).symm)
      hdisj1).cg_s (hunion1.trans (tri_p12 a b c))
    exact ⟨_, by simp only [List.length_append, List.length_singleton]; omega,
      by simp only [List.length_append, List.length_singleton]; omega, hall⟩
private lemma cut_c3 {a b c : Plane} {r : ℝ} (hnd : cross a b c ≠ 0) (hr : 0 < r)
    (hbc : r < dist b c) (hac_ge : dist b c ≤ dist a c) (hab_ge : dist a c ≤ dist a b)
    (hab2 : dist a b < 2 * r) :
    ∃ L : List (Plane × Plane × Plane),
      1 ≤ L.length ∧ L.length ≤ 11 ∧ TriCut (tri a b c) r L := by
  have hac : r < dist a c := lt_of_lt_of_le hbc hac_ge
  have hab : r < dist a b := lt_of_lt_of_le hac hab_ge
  have hab_pos : 0 < dist a b := lt_trans hr hab; have hac_pos : 0 < dist a c := lt_trans hr hac
  have hcos : dist a b * dist a c ≤ dist a b ^ 2 + dist a c ^ 2 - dist b c ^ 2 := by
    have : dist b c ^ 2 ≤ dist a c ^ 2 := sq_le_sq' (by linarith) hac_ge
    nlinarith [sq_nonneg (dist a b - dist a c)]
  let sp : ℝ := r / dist a b; let sq_t : ℝ := r / dist a c
  have hsp0 : 0 < sp := div_pos hr hab_pos; have hsp1 : sp < 1 := (div_lt_one hab_pos).mpr hab
  have hsq0 : 0 < sq_t := div_pos hr hac_pos; have hsq1 : sq_t < 1 := (div_lt_one hac_pos).mpr hac
  let p := lerp a b sp
  have hap : dist a p = r := by rw [dl_l a b hsp0.le]; exact div_mul_cancel₀ r hab_pos.ne'
  have hpb : dist p b = dist a b - r := by
    have := hab_pos.ne'; rw [dl_r a b hsp1.le]; simp only [sp]; field_simp
  have hpq_le : ∀ t : ℝ, 0 < t → t ≤ sq_t → dist p (lerp a c t) ≤ r := by
    intro t ht0 htle
    have htr : t * dist a c ≤ r := by
      calc t * dist a c ≤ sq_t * dist a c := mul_le_mul_of_nonneg_right htle hac_pos.le
        _ = r := div_mul_cancel₀ r hac_pos.ne'
    have hdsq : dist p (lerp a c t) ^ 2 ≤ r ^ 2 := by
      rw [dist_sq_lerp_lerp]
      have h1 : sp * dist a b = r := div_mul_cancel₀ r hab_pos.ne'
      have h2 : sp ^ 2 * dist a b ^ 2 = r ^ 2 := by linear_combination (sp * dist a b + r) * h1
      have h3 : sp * t * (dist a b * dist a c) ≤
          sp * t * (dist a b ^ 2 + dist a c ^ 2 - dist b c ^ 2) :=
        mul_le_mul_of_nonneg_left hcos (mul_pos hsp0 ht0).le
      have h4 : sp * t * (dist a b * dist a c) = r * (t * dist a c) := by
        calc sp * t * (dist a b * dist a c) = (sp * dist a b) * (t * dist a c) := by ring
          _ = r * (t * dist a c) := by rw [h1]
      linarith [show t ^ 2 * dist a c ^ 2 ≤ r * (t * dist a c) by
        rw [← mul_pow, sq]; exact mul_le_mul_of_nonneg_right htr (mul_pos ht0 hac_pos).le]
    exact (sq_le_sq₀ dist_nonneg hr.le).mp hdsq
  obtain ⟨hc1, hc2, hdisj1, hunion1⟩ := sp_t hnd hsp0 hsp1
  have hpc_max : dist p c < 2 * r := by
    have := dlp_m c a b hsp0.le hsp1.le
    rw [dist_comm c p, dist_comm c a, dist_comm c b] at this
    exact lt_of_le_of_lt this (max_lt (by linarith) (by linarith))
  by_cases hpc : r ≤ dist p c
  · let q := lerp a c sq_t
    have haq : dist a q = r := by rw [dl_l a c hsq0.le]; exact div_mul_cancel₀ r hac_pos.ne'
    have hqc : dist q c = dist a c - r := by
      have := hac_pos.ne'; rw [dl_r a c hsq1.le]; simp only [sq_t]; field_simp
    have hacp_nd : cross a c p ≠ 0 := by
      have : cross a c p = -cross a p c := by unfold cross; ring
      rw [this]; exact neg_ne_zero.mpr hc1
    obtain ⟨hc3, hc4, hdisj3, hunion3⟩ := sp_t hacp_nd hsq0 hsq1
    have hd_apq : Metric.diam (tri a q p) = r := by
      rw [dm_tr, haq, dist_comm q p, dist_comm p a, hap]
      exact max_eq_left (max_le (hpq_le sq_t hsq0 le_rfl) le_rfl)
    obtain ⟨L1, hL1a, hL1b, hL1⟩ := cut_c1
      (show cross p c q ≠ 0 by
        have : cross p c q = -cross q c p := by unfold cross; ring
        rw [this]; exact neg_ne_zero.mpr hc4)
      hr hpc hpc_max (hpq_le sq_t hsq0 le_rfl) (by rw [dist_comm]; linarith)
    have hsub1 := ((TriCut.single hr hc3 hd_apq).append
      (hL1.cg_s (((tri_p12 p q c).trans (tr_cy c p q)).trans (tr_cy q c p)))
        hdisj3).cg_s
        (hunion3.trans (tri_p12 a p c))
    have hL2_ex : ∃ L2, 1 ≤ L2.length ∧ L2.length ≤ 7 ∧ TriCut (tri p b c) r L2 := by
      by_cases hpceq : dist p c = r
      · obtain ⟨L2, ha, hb, hL⟩ := cut_c1
          (show cross b c p ≠ 0 by rwa [cr_cyc p b c])
          hr hbc.le (by linarith) (by rw [dist_comm]; linarith) (by rw [dist_comm]; exact hpceq.le)
        exact ⟨L2, ha, le_trans hb (by norm_num), hL.cg_s (tr_cy p b c)⟩
      · have hpc_gt : r < dist p c := lt_of_le_of_ne hpc (Ne.symm hpceq)
        rcases le_total (dist p c) (dist b c) with hle | hle
        · obtain ⟨L2, ha, hb, hL⟩ := cut_c2
            (show cross c b p ≠ 0 by
              have : cross c b p = -cross p b c := by unfold cross; ring
              rw [this]; exact neg_ne_zero.mpr hc2)
            hr (by rw [dist_comm]; exact hbc) (by rw [dist_comm]; linarith)
            (by rw [dist_comm]; exact hpc_gt) (by rw [dist_comm c p, dist_comm c b]; exact hle)
            (by rw [dist_comm]; linarith)
          exact ⟨L2, ha, hb, hL.cg_s ((tr_01 b c p).trans (tr_cy p b c))⟩
        · obtain ⟨L2, ha, hb, hL⟩ := cut_c2
            (show cross c p b ≠ 0 by rwa [← cr_cyc c p b])
            hr (by rw [dist_comm]; exact hpc_gt) (by rw [dist_comm]; exact hpc_max)
            (by rw [dist_comm]; exact hbc) (by rw [dist_comm c b, dist_comm c p]; exact hle)
            (by linarith)
          exact ⟨L2, ha, hb, hL.cg_s (tr_cy c p b).symm⟩
    obtain ⟨L2, hL2a, hL2b, hL2⟩ := hL2_ex
    have hall := (hsub1.append hL2 hdisj1).cg_s hunion1
    exact ⟨_, by simp only [List.length_append, List.length_singleton]; omega,
      by simp only [List.length_append, List.length_singleton]; omega, hall⟩
  · have hpc_lt : dist p c < r := lt_of_not_ge hpc
    let t2 : ℝ := 1 - sq_t
    have ht20 : 0 < t2 := by linarith
    have ht2_le : t2 ≤ sq_t := by
      have : dist a c < 2 * r := by linarith
      have : 1 < 2 * sq_t := by
        simp only [sq_t]; rw [mul_div_assoc', one_lt_div hac_pos]; linarith
      linarith
    have ht21 : t2 < 1 := by linarith
    let q2 := lerp a c t2
    have hq2c : dist q2 c = r := by
      rw [dl_r a c ht21.le]; simp only [t2, sub_sub_cancel, sq_t]
      exact div_mul_cancel₀ r hac_pos.ne'
    have hacp_nd : cross a c p ≠ 0 := by
      have : cross a c p = -cross a p c := by unfold cross; ring
      rw [this]; exact neg_ne_zero.mpr hc1
    obtain ⟨hc3, hc4, hdisj3, hunion3⟩ := sp_t hacp_nd ht20 ht21
    have haq2 : dist a q2 ≤ r := by
      rw [dl_l a c ht20.le]
      calc t2 * dist a c ≤ sq_t * dist a c := mul_le_mul_of_nonneg_right ht2_le hac_pos.le
        _ = r := div_mul_cancel₀ r hac_pos.ne'
    have hpq2 : dist p q2 ≤ r := hpq_le t2 ht20 ht2_le
    have hd_aq2p : Metric.diam (tri a q2 p) = r := by
      rw [dm_tr, dist_comm q2 p, dist_comm p a, hap]
      refine le_antisymm (max_le haq2 (max_le hpq2 le_rfl))
        (le_trans (le_max_right _ _) (le_max_right _ _))
    have hd_q2cp : Metric.diam (tri q2 c p) = r := by
      rw [dm_tr, hq2c, dist_comm c p]; exact max_eq_left (max_le hpc_lt.le hpq2)
    obtain ⟨L2, hL2a, hL2b, hL2⟩ := cut_c1
      (show cross b c p ≠ 0 by
        have : cross b c p = cross p b c := by unfold cross; ring
        rwa [this])
      hr hbc.le (by linarith) (by rw [dist_comm]; linarith) (by rw [dist_comm]; exact hpc_lt.le)
    have hsub1 := ((TriCut.single hr hc3 hd_aq2p).append
      (TriCut.single hr hc4 hd_q2cp) hdisj3).cg_s
        (hunion3.trans (tri_p12 a p c))
    have hall := (hsub1.append (hL2.cg_s (tr_cy p b c)) hdisj1).cg_s hunion1
    exact ⟨_, by simp only [List.length_append, List.length_singleton]; omega,
      by simp only [List.length_append, List.length_singleton]; omega, hall⟩
private lemma cut_tri_half {a b c : Plane} {r : ℝ} (hnd : cross a b c ≠ 0)
    (hr1 : Metric.diam (tri a b c) / 2 ≤ r) (hr2 : r ≤ Metric.diam (tri a b c)) :
    ∃ L : List (Plane × Plane × Plane),
      1 ≤ L.length ∧ L.length ≤ 11 ∧ TriCut (tri a b c) r L := by
  have hd_pos : 0 < Metric.diam (tri a b c) := by
    have : 0 < dist a b := dist_pos.mpr fun e => hnd (by subst e; unfold cross; ring)
    exact lt_of_lt_of_le this (by rw [dm_tr]; exact le_max_left _ _)
  have hr : 0 < r := by linarith
  by_cases heq_top : r = Metric.diam (tri a b c)
  · exact ⟨[(a, b, c)], le_rfl, by norm_num, TriCut.single hr hnd heq_top.symm⟩
  · by_cases heq_bot : r = Metric.diam (tri a b c) / 2
    · obtain ⟨L, hlen, hL⟩ := cut_tri_mid hnd
      exact ⟨L, by omega, by omega, heq_bot ▸ hL⟩
    · have hr_gt : Metric.diam (tri a b c) / 2 < r := lt_of_le_of_ne hr1 (Ne.symm heq_bot)
      have hr_lt : r < Metric.diam (tri a b c) := lt_of_le_of_ne hr2 heq_top
      have hsorted : ∀ u v w : Plane, cross u v w ≠ 0 →
          dist w v ≤ dist u w → dist u w ≤ dist u v →
          r < dist u v → dist u v < 2 * r →
          ∃ L, 1 ≤ L.length ∧ L.length ≤ 11 ∧ TriCut (tri u v w) r L := by
        intro u v w hcr h1 h2 h3 h4
        by_cases hle1 : dist u w ≤ r
        · obtain ⟨L, ha, hb, hL⟩ := cut_c1 hcr hr h3.le h4 hle1
            (by rw [dist_comm]; exact le_trans h1 hle1)
          exact ⟨L, ha, le_trans hb (by norm_num), hL⟩
        · by_cases hle2 : dist v w ≤ r
          · obtain ⟨L, ha, hb, hL⟩ := cut_c2 hcr hr h3 h4 (lt_of_not_ge hle1) h2 hle2
            exact ⟨L, ha, le_trans hb (by norm_num), hL⟩
          · exact cut_c3 hcr hr (lt_of_not_ge hle2) (by rwa [dist_comm]) h2 h4
      have hord : ∃ u v w : Plane, tri u v w = tri a b c ∧ cross u v w ≠ 0 ∧
          dist w v ≤ dist u w ∧ dist u w ≤ dist u v := by
        have hperm_ok : ∀ u v w : Plane, tri u v w = tri a b c → cross u v w ≠ 0 →
            dist v w ≤ dist u v → dist u w ≤ dist u v →
            ∃ u' v' w' : Plane, tri u' v' w' = tri a b c ∧ cross u' v' w' ≠ 0 ∧
              dist w' v' ≤ dist u' w' ∧ dist u' w' ≤ dist u' v' := by
          intro u v w ht hcr hvw huw
          rcases le_total (dist v w) (dist u w) with h | h
          · exact ⟨u, v, w, ht, hcr, by rwa [dist_comm], huw⟩
          · refine ⟨v, u, w, (tr_01 u v w).trans ht, ?_,
              by rwa [dist_comm w u], by rwa [dist_comm v u]⟩
            have : cross v u w = -cross u v w := by unfold cross; ring
            rw [this]; exact neg_ne_zero.mpr hcr
        rcases le_total (max (dist b c) (dist c a)) (dist a b) with h1 | h1
        · exact hperm_ok a b c rfl hnd (le_trans (le_max_left _ _) h1)
            (by rw [dist_comm]; exact le_trans (le_max_right _ _) h1)
        · rcases le_total (dist c a) (dist b c) with h2 | h2
          · rw [max_eq_left h2] at h1
            exact hperm_ok b c a (tr_cy a b c) (by rwa [cr_cyc a b c])
              h2 (by rwa [dist_comm b a])
          · rw [max_eq_right h2] at h1
            exact hperm_ok c a b (tr_cy c a b).symm (by rwa [← cr_cyc c a b])
              h1 (by rw [dist_comm c b]; exact h2)
      obtain ⟨u, v, w, ht, hcr, h1, h2⟩ := hord
      have hduv : Metric.diam (tri a b c) = dist u v := by
        rw [← ht, dm_tr, dist_comm v w, dist_comm w u]
        exact max_eq_left (max_le (le_trans h1 h2) h2)
      obtain ⟨L, ha, hb, hL⟩ := hsorted u v w hcr h1 h2 (by linarith) (by linarith)
      exact ⟨L, ha, hb, hL.cg_s ht⟩
private noncomputable def gridPt (a b c : Plane) (k i j : ℕ) : Plane :=
  a + ((i : ℝ) / (k : ℝ)) • (b - a) + ((j : ℝ) / (k : ℝ)) • (c - a)
private lemma grid_mem (a b c : Plane) {k i j : ℕ} (hk : 1 ≤ k) (hij : i + j ≤ k) :
    gridPt a b c k i j ∈ tri a b c := by
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hijr : (i : ℝ) + (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hij
  rw [mem_tri]
  refine ⟨1 - ((i : ℝ) + (j : ℝ)) / (k : ℝ), (i : ℝ) / (k : ℝ), (j : ℝ) / (k : ℝ),
    ?_, by positivity, by positivity, by ring, ?_⟩
  · rw [sub_nonneg, div_le_one hk0]; exact hijr
  · unfold gridPt; rw [add_div]; module
private lemma diam_tri_homothety (a b c o : Plane) (s : ℝ) :
    Metric.diam (tri (o + s • a) (o + s • b) (o + s • c)) = |s| * Metric.diam (tri a b c) := by
  have hd : ∀ p q : Plane, dist (o + s • p) (o + s • q) = |s| * dist p q := fun p q => by
    rw [dist_eq_norm, dist_eq_norm, show (o + s • p) - (o + s • q) = s • (p - q) by module,
      norm_smul, Real.norm_eq_abs]
  have hpos : 0 ≤ |s| := abs_nonneg s
  rw [dm_tr, dm_tr, hd, hd, hd, ← mul_max_of_nonneg _ _ hpos, ← mul_max_of_nonneg _ _ hpos]
private lemma cut_grd {a b c : Plane} (hnd : cross a b c ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ L : List (Plane × Plane × Plane),
      1 ≤ L.length ∧ L.length ≤ k ^ 2 ∧
      TriCut (tri a b c) (Metric.diam (tri a b c) / (k : ℝ)) L := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hd_pos : 0 < Metric.diam (tri a b c) := by
    have : 0 < dist a b := dist_pos.mpr fun e => hnd (by subst e; unfold cross; ring)
    exact lt_of_lt_of_le this (by rw [dm_tr]; exact le_max_left _ _)
  let s : ℝ := 1 / (k : ℝ)
  have hs_pos : 0 < s := by positivity
  let upTri (p : Fin k × Fin k) : Plane × Plane × Plane :=
    (gridPt a b c k p.1.1 p.2.1,
     gridPt a b c k (p.1.1 + 1) p.2.1,
     gridPt a b c k p.1.1 (p.2.1 + 1))
  let dnTri (p : Fin k × Fin k) : Plane × Plane × Plane :=
    (gridPt a b c k (p.1.1 + 1) (p.2.1 + 1),
     gridPt a b c k p.1.1 (p.2.1 + 1),
     gridPt a b c k (p.1.1 + 1) p.2.1)
  let pairs : List (Fin k × Fin k) :=
    (List.finRange k).flatMap fun i => (List.finRange k).map fun j => (i, j)
  have hpairs_nodup : pairs.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun i _ => (List.nodup_finRange k).map fun j₁ j₂ h =>
      (Prod.mk.inj h).2, ?_⟩
    refine (List.nodup_finRange k).imp fun {i₁ i₂} hne p hp1 hp2 => ?_
    obtain ⟨j₁, _, rfl⟩ := List.mem_map.mp hp1; obtain ⟨j₂, _, h2⟩ := List.mem_map.mp hp2
    exact hne (Prod.mk.inj h2).1.symm
  have hpairs_mem : ∀ p : Fin k × Fin k, p ∈ pairs := fun ⟨i, j⟩ =>
    List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
  let upIdx : List (Fin k × Fin k) :=
    pairs.flatMap fun p => @ite _ (p.1.1 + p.2.1 + 1 ≤ k) (Classical.propDecidable _) [p] []
  let dnIdx : List (Fin k × Fin k) :=
    pairs.flatMap fun p => @ite _ (p.1.1 + p.2.1 + 2 ≤ k) (Classical.propDecidable _) [p] []
  have hup_mem : ∀ p, p ∈ upIdx ↔ p.1.1 + p.2.1 + 1 ≤ k := fun p => by
    simp only [upIdx, List.mem_flatMap]; constructor
    · rintro ⟨q, _, hq⟩
      by_cases h : q.1.1 + q.2.1 + 1 ≤ k
      · rw [if_pos h] at hq; rw [List.mem_singleton.mp hq]; exact h
      · rw [if_neg h] at hq; cases hq
    · intro h; refine ⟨p, hpairs_mem p, ?_⟩; rw [if_pos h]; exact List.mem_singleton_self p
  have hdn_mem : ∀ p, p ∈ dnIdx ↔ p.1.1 + p.2.1 + 2 ≤ k := fun p => by
    simp only [dnIdx, List.mem_flatMap]; constructor
    · rintro ⟨q, _, hq⟩
      by_cases h : q.1.1 + q.2.1 + 2 ≤ k
      · rw [if_pos h] at hq; rw [List.mem_singleton.mp hq]; exact h
      · rw [if_neg h] at hq; cases hq
    · intro h; refine ⟨p, hpairs_mem p, ?_⟩; rw [if_pos h]; exact List.mem_singleton_self p
  have hup_nd : upIdx.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun p _ => by by_cases h : p.1.1 + p.2.1 + 1 ≤ k <;> simp [h],
      hpairs_nodup.imp fun {p₁ p₂} hne q h1 h2 => ?_⟩
    dsimp only at h1 h2
    by_cases c1 : p₁.1.1 + p₁.2.1 + 1 ≤ k
    · rw [if_pos c1, List.mem_singleton] at h1
      by_cases c2 : p₂.1.1 + p₂.2.1 + 1 ≤ k
      · rw [if_pos c2, List.mem_singleton] at h2; exact hne (h1.symm.trans h2)
      · rw [if_neg c2] at h2; cases h2
    · rw [if_neg c1] at h1; cases h1
  have hdn_nd : dnIdx.Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun p _ => by by_cases h : p.1.1 + p.2.1 + 2 ≤ k <;> simp [h],
      hpairs_nodup.imp fun {p₁ p₂} hne q h1 h2 => ?_⟩
    dsimp only at h1 h2
    by_cases c1 : p₁.1.1 + p₁.2.1 + 2 ≤ k
    · rw [if_pos c1, List.mem_singleton] at h1
      by_cases c2 : p₂.1.1 + p₂.2.1 + 2 ≤ k
      · rw [if_pos c2, List.mem_singleton] at h2; exact hne (h1.symm.trans h2)
      · rw [if_neg c2] at h2; cases h2
    · rw [if_neg c1] at h1; cases h1
  let gu (x : Plane) : ℝ := (k : ℝ) * (cross a x c / cross a b c)
  let gv (x : Plane) : ℝ := (k : ℝ) * (cross a b x / cross a b c)
  have hgu_pt : ∀ i j : ℕ, gu (gridPt a b c k i j) = (i : ℝ) := fun i j => by
    have hcr : cross a (gridPt a b c k i j) c = ((i : ℝ) / (k : ℝ)) * cross a b c := by
      unfold gridPt cross; simp only [px_add, py_add, px_smul, py_smul, px_sub, py_sub]; ring
    simp only [gu, hcr, mul_div_cancel_right₀ _ hnd, mul_div_cancel₀ _ hk_ne]
  have hgv_pt : ∀ i j : ℕ, gv (gridPt a b c k i j) = (j : ℝ) := fun i j => by
    have hcr : cross a b (gridPt a b c k i j) = ((j : ℝ) / (k : ℝ)) * cross a b c := by
      unfold gridPt cross; simp only [px_add, py_add, px_smul, py_smul, px_sub, py_sub]; ring
    simp only [gv, hcr, mul_div_cancel_right₀ _ hnd, mul_div_cancel₀ _ hk_ne]
  have hgu_aff : ∀ p₀ p₁ p₂ : Plane, ∀ w₀ w₁ w₂ : ℝ, w₀ + w₁ + w₂ = 1 →
      gu (w₀ • p₀ + w₁ • p₁ + w₂ • p₂) = w₀ * gu p₀ + w₁ * gu p₁ + w₂ * gu p₂ := by
    intro p₀ p₁ p₂ w₀ w₁ w₂ hw
    have : cross a (w₀ • p₀ + w₁ • p₁ + w₂ • p₂) c =
        w₀ * cross a p₀ c + w₁ * cross a p₁ c + w₂ * cross a p₂ c := by
      rw [cs12, cr_br a c p₀ p₁ p₂ w₀ w₁ w₂ hw,
        cs12 a c p₀, cs12 a c p₁, cs12 a c p₂]; ring
    simp only [gu, this]; field_simp
  have hgv_aff : ∀ p₀ p₁ p₂ : Plane, ∀ w₀ w₁ w₂ : ℝ, w₀ + w₁ + w₂ = 1 →
      gv (w₀ • p₀ + w₁ • p₁ + w₂ • p₂) = w₀ * gv p₀ + w₁ * gv p₁ + w₂ * gv p₂ := by
    intro p₀ p₁ p₂ w₀ w₁ w₂ hw; simp only [gv, cr_br a b p₀ p₁ p₂ w₀ w₁ w₂ hw]; field_simp
  have hup_cr : ∀ p : Fin k × Fin k, cross (upTri p).1 (upTri p).2.1 (upTri p).2.2 =
      s ^ 2 * cross a b c := fun p => by
    simp only [upTri, gridPt, s, Nat.cast_add, Nat.cast_one, cross,
      px_add, py_add, px_smul, py_smul, px_sub, py_sub]; field_simp; ring
  have hdn_cr : ∀ p : Fin k × Fin k, cross (dnTri p).1 (dnTri p).2.1 (dnTri p).2.2 =
      s ^ 2 * cross a b c := fun p => by
    simp only [dnTri, gridPt, s, Nat.cast_add, Nat.cast_one, cross,
      px_add, py_add, px_smul, py_smul, px_sub, py_sub]; field_simp; ring
  have hup_diam : ∀ p : Fin k × Fin k,
      Metric.diam (tri (upTri p).1 (upTri p).2.1 (upTri p).2.2) =
      Metric.diam (tri a b c) / (k : ℝ) := fun p => by
    let o : Plane := gridPt a b c k p.1.1 p.2.1 - s • a
    have e0 : (upTri p).1 = o + s • a := by simp [upTri, o]
    have e1 : (upTri p).2.1 = o + s • b := by
      simp only [upTri, o, gridPt, s, Nat.cast_add, Nat.cast_one, add_div]; module
    have e2 : (upTri p).2.2 = o + s • c := by
      simp only [upTri, o, gridPt, s, Nat.cast_add, Nat.cast_one, add_div]; module
    rw [e0, e1, e2, diam_tri_homothety a b c o s, abs_of_pos hs_pos]; simp only [s]; ring
  have hdn_diam : ∀ p : Fin k × Fin k,
      Metric.diam (tri (dnTri p).1 (dnTri p).2.1 (dnTri p).2.2) =
      Metric.diam (tri a b c) / (k : ℝ) := fun p => by
    let o : Plane := gridPt a b c k (p.1.1 + 1) (p.2.1 + 1) + s • a
    have e0 : (dnTri p).1 = o + (-s) • a := by simp [dnTri, o]
    have e1 : (dnTri p).2.1 = o + (-s) • b := by
      simp only [dnTri, o, gridPt, s, Nat.cast_add, Nat.cast_one, add_div]; module
    have e2 : (dnTri p).2.2 = o + (-s) • c := by
      simp only [dnTri, o, gridPt, s, Nat.cast_add, Nat.cast_one, add_div]; module
    rw [e0, e1, e2, diam_tri_homothety a b c o (-s), abs_neg, abs_of_pos hs_pos]
    simp only [s]; ring
  have hint_bary : ∀ p₀ p₁ p₂ x : Plane, cross p₀ p₁ p₂ ≠ 0 →
      x ∈ interior (tri p₀ p₁ p₂) →
      ∃ w₀ w₁ w₂ : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        x = w₀ • p₀ + w₁ • p₁ + w₂ • p₂ := by
    intro p₀ p₁ p₂ x hcr hx; rw [int_tri_eq hcr] at hx
    obtain ⟨h1, h2, h3⟩ := hx; obtain ⟨hs, heq⟩ := bary_id hcr x
    exact ⟨_, _, _, h1, h2, h3, hs, heq⟩
  have hup_int : ∀ p : Fin k × Fin k, ∀ x ∈ interior (tri (upTri p).1 (upTri p).2.1 (upTri p).2.2),
      (p.1.1 : ℝ) < gu x ∧ (p.2.1 : ℝ) < gv x ∧ gu x + gv x < (p.1.1 : ℝ) + (p.2.1 : ℝ) + 1 := by
    intro p x hx
    have hcr : cross (upTri p).1 (upTri p).2.1 (upTri p).2.2 ≠ 0 := by
      rw [hup_cr]; exact mul_ne_zero (pow_ne_zero 2 hs_pos.ne') hnd
    obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hws, rfl⟩ := hint_bary _ _ _ x hcr hx
    have hu := hgu_aff (upTri p).1 (upTri p).2.1 (upTri p).2.2 w₀ w₁ w₂ hws
    have hv := hgv_aff (upTri p).1 (upTri p).2.1 (upTri p).2.2 w₀ w₁ w₂ hws
    simp only [upTri, hgu_pt, hgv_pt, Nat.cast_add, Nat.cast_one] at hu hv
    have e1 : (w₀ + w₁ + w₂) * (p.1.1 : ℝ) = p.1.1 := by rw [hws, one_mul]
    have e2 : (w₀ + w₁ + w₂) * (p.2.1 : ℝ) = p.2.1 := by rw [hws, one_mul]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hdn_int : ∀ p : Fin k × Fin k, ∀ x ∈ interior (tri (dnTri p).1 (dnTri p).2.1 (dnTri p).2.2),
      gu x < (p.1.1 : ℝ) + 1 ∧ gv x < (p.2.1 : ℝ) + 1 ∧
      (p.1.1 : ℝ) + (p.2.1 : ℝ) + 1 < gu x + gv x := by
    intro p x hx
    have hcr : cross (dnTri p).1 (dnTri p).2.1 (dnTri p).2.2 ≠ 0 := by
      rw [hdn_cr]; exact mul_ne_zero (pow_ne_zero 2 hs_pos.ne') hnd
    obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hws, rfl⟩ := hint_bary _ _ _ x hcr hx
    have hu := hgu_aff (dnTri p).1 (dnTri p).2.1 (dnTri p).2.2 w₀ w₁ w₂ hws
    have hv := hgv_aff (dnTri p).1 (dnTri p).2.1 (dnTri p).2.2 w₀ w₁ w₂ hws
    simp only [dnTri, hgu_pt, hgv_pt, Nat.cast_add, Nat.cast_one] at hu hv
    have e1 : (w₀ + w₁ + w₂) * (p.1.1 : ℝ) = p.1.1 := by rw [hws, one_mul]
    have e2 : (w₀ + w₁ + w₂) * (p.2.1 : ℝ) = p.2.1 := by rw [hws, one_mul]
    exact ⟨by linarith, by linarith, by linarith⟩
  let L : List (Plane × Plane × Plane) := upIdx.map upTri ++ dnIdx.map dnTri
  have hlen_le : L.length ≤ k ^ 2 := by
    let comp (p : Fin k × Fin k) : Fin k × Fin k :=
      (⟨k - 1 - p.1.1, by omega⟩, ⟨k - 1 - p.2.1, by omega⟩)
    have hcomp_inj : Function.Injective comp := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
      have h1 : k - 1 - a₁.1 = k - 1 - a₂.1 := congrArg (fun q : Fin k × Fin k => q.1.1) h
      have h2 : k - 1 - b₁.1 = k - 1 - b₂.1 := congrArg (fun q : Fin k × Fin k => q.2.1) h
      ext <;> dsimp <;> omega
    let comb : List (Fin k × Fin k) := upIdx ++ dnIdx.map comp
    have hcomb_nd : comb.Nodup := by
      refine List.nodup_append.mpr ⟨hup_nd, hdn_nd.map hcomp_inj, fun p hp q hq => ?_⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      have h1 := (hup_mem p).mp hp; have h2 := (hdn_mem r).mp hr
      intro heq; subst heq
      have hr1 := r.1.2; have hr2 := r.2.2; dsimp [comp] at h1; omega
    have hcard := Finset.card_le_card (Finset.subset_univ comb.toFinset)
    rw [List.toFinset_card_of_nodup hcomb_nd] at hcard
    simp only [comb, L, List.length_append, List.length_map, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, sq] at hcard ⊢
    exact hcard
  have hlen_pos : 1 ≤ L.length := by
    have h0 : ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin k × Fin k) ∈ upIdx :=
      (hup_mem _).mpr (by dsimp; omega)
    exact List.length_pos_of_mem (List.mem_append_left _ (List.mem_map_of_mem h0))
  refine ⟨L, hlen_pos, hlen_le, div_pos hd_pos hk_pos, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
      rw [hup_cr]; exact mul_ne_zero (pow_ne_zero 2 hs_pos.ne') hnd
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h
      rw [hdn_cr]; exact mul_ne_zero (pow_ne_zero 2 hs_pos.ne') hnd
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h; exact hup_diam p
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h; exact hdn_diam p
  · have hne_nat : ∀ p q : Fin k × Fin k, p ≠ q →
        p.1.1 + 1 ≤ q.1.1 ∨ q.1.1 + 1 ≤ p.1.1 ∨ p.2.1 + 1 ≤ q.2.1 ∨ q.2.1 + 1 ≤ p.2.1 := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hne
      have : a₁.1 ≠ a₂.1 ∨ b₁.1 ≠ b₂.1 := by by_contra hc; apply hne; ext <;> dsimp <;> omega
      dsimp; omega
    refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr ?_, List.pairwise_map.mpr ?_, ?_⟩
    · refine hup_nd.imp fun {p q} hne => Set.disjoint_left.mpr fun x hxp hxq => ?_
      obtain ⟨u1, v1, s1⟩ := hup_int p x hxp; obtain ⟨u2, v2, s2⟩ := hup_int q x hxq
      rcases hne_nat p q hne with h | h | h | h
      · have : (p.1.1 : ℝ) + 1 ≤ (q.1.1 : ℝ) := by exact_mod_cast h
        linarith
      · have : (q.1.1 : ℝ) + 1 ≤ (p.1.1 : ℝ) := by exact_mod_cast h
        linarith
      · have : (p.2.1 : ℝ) + 1 ≤ (q.2.1 : ℝ) := by exact_mod_cast h
        linarith
      · have : (q.2.1 : ℝ) + 1 ≤ (p.2.1 : ℝ) := by exact_mod_cast h
        linarith
    · refine hdn_nd.imp fun {p q} hne => Set.disjoint_left.mpr fun x hxp hxq => ?_
      obtain ⟨u1, v1, s1⟩ := hdn_int p x hxp; obtain ⟨u2, v2, s2⟩ := hdn_int q x hxq
      rcases hne_nat p q hne with h | h | h | h
      · have : (p.1.1 : ℝ) + 1 ≤ (q.1.1 : ℝ) := by exact_mod_cast h
        linarith
      · have : (q.1.1 : ℝ) + 1 ≤ (p.1.1 : ℝ) := by exact_mod_cast h
        linarith
      · have : (p.2.1 : ℝ) + 1 ≤ (q.2.1 : ℝ) := by exact_mod_cast h
        linarith
      · have : (q.2.1 : ℝ) + 1 ≤ (p.2.1 : ℝ) := by exact_mod_cast h
        linarith
    · intro t₁ ht₁ t₂ ht₂
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht₁; obtain ⟨q, _, rfl⟩ := List.mem_map.mp ht₂
      refine Set.disjoint_left.mpr fun x hxp hxq => ?_
      obtain ⟨u1, v1, s1⟩ := hup_int p x hxp; obtain ⟨u2, v2, s2⟩ := hdn_int q x hxq
      by_cases hs : p.1.1 + p.2.1 ≤ q.1.1 + q.2.1
      · have : (p.1.1 : ℝ) + (p.2.1 : ℝ) ≤ (q.1.1 : ℝ) + (q.2.1 : ℝ) := by exact_mod_cast hs
        linarith
      · rcases (show q.1.1 + 1 ≤ p.1.1 ∨ q.2.1 + 1 ≤ p.2.1 by omega) with h | h
        · have : (q.1.1 : ℝ) + 1 ≤ (p.1.1 : ℝ) := by exact_mod_cast h
          linarith
        · have : (q.2.1 : ℝ) + 1 ≤ (p.2.1 : ℝ) := by exact_mod_cast h
          linarith
  · refine Set.Subset.antisymm (Set.iUnion₂_subset fun t ht => ?_) (fun x hx => ?_)
    · have hsub : ∀ p₀ p₁ p₂, p₀ ∈ tri a b c → p₁ ∈ tri a b c → p₂ ∈ tri a b c →
          tri p₀ p₁ p₂ ⊆ tri a b c := fun p₀ p₁ p₂ h0 h1 h2 =>
        convexHull_min (by rintro _ (rfl | rfl | rfl) <;> assumption) (convex_convexHull ℝ _)
      rcases List.mem_append.mp ht with h | h
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
        have hle := (hup_mem p).mp hp
        exact hsub _ _ _ (grid_mem a b c hk (by omega))
          (grid_mem a b c hk (by omega)) (grid_mem a b c hk (by omega))
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
        have hle := (hdn_mem p).mp hp
        exact hsub _ _ _ (grid_mem a b c hk (by omega))
          (grid_mem a b c hk (by omega)) (grid_mem a b c hk (by omega))
    · rw [mem_tri] at hx
      obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hws, rfl⟩ := hx; let u : ℝ := (k : ℝ) * w₁
      let v : ℝ := (k : ℝ) * w₂
      have hu0 : 0 ≤ u := by positivity
      have hv0 : 0 ≤ v := by positivity
      have huv : u + v ≤ (k : ℝ) := by
        dsimp [u, v]; linarith [mul_nonneg hw₀ (Nat.cast_nonneg (α := ℝ) k),
          show (w₀ + w₁ + w₂) * (k : ℝ) = k by rw [hws, one_mul]]
      have hpt_eq : w₀ • a + w₁ • b + w₂ • c =
          a + (u / (k : ℝ)) • (b - a) + (v / (k : ℝ)) • (c - a) := by
        rw [show u / (k : ℝ) = w₁ from mul_div_cancel_left₀ w₁ hk_ne,
          show v / (k : ℝ) = w₂ from mul_div_cancel_left₀ w₂ hk_ne,
          show w₀ = 1 - w₁ - w₂ by linarith]; module
      have hmem_up : ∀ i j : ℕ, (hi : i < k) → (hj : j < k) → i + j + 1 ≤ k →
          (i : ℝ) ≤ u → (j : ℝ) ≤ v → u + v ≤ (i : ℝ) + (j : ℝ) + 1 →
          w₀ • a + w₁ • b + w₂ • c ∈ ⋃ t ∈ L, tri t.1 t.2.1 t.2.2 := by
        intro i j hi hj hij hiu hjv hsum
        let p : Fin k × Fin k := (⟨i, hi⟩, ⟨j, hj⟩)
        refine Set.mem_biUnion
          (List.mem_append_left _ (List.mem_map_of_mem ((hup_mem p).mpr hij))) ?_
        rw [mem_tri]
        refine ⟨1 - (u - i) - (v - j), u - i, v - j, by linarith, by linarith, by linarith,
          by ring, ?_⟩
        rw [hpt_eq]; simp only [upTri, p, gridPt, Nat.cast_add, Nat.cast_one, add_div]; module
      by_cases huk : (k : ℝ) ≤ u
      · have hveq : v = 0 := by linarith
        have hueq : u = (k : ℝ) := by linarith
        exact hmem_up (k - 1) 0 (by omega) (by omega) (by omega)
          (by rw [Nat.cast_sub hk, Nat.cast_one]; linarith) (by simp [hveq])
          (by rw [Nat.cast_sub hk, Nat.cast_one]; simp [hueq, hveq])
      · by_cases hvk : (k : ℝ) ≤ v
        · have hueq : u = 0 := by linarith
          have hveq : v = (k : ℝ) := by linarith
          exact hmem_up 0 (k - 1) (by omega) (by omega) (by omega)
            (by simp [hueq]) (by rw [Nat.cast_sub hk, Nat.cast_one]; linarith)
            (by rw [Nat.cast_sub hk, Nat.cast_one]; simp [hueq, hveq])
        · let i : ℕ := Nat.floor u; let j : ℕ := Nat.floor v
          have hiu : (i : ℝ) ≤ u := Nat.floor_le hu0
          have hui : u < (i : ℝ) + 1 := Nat.lt_floor_add_one u
          have hjv : (j : ℝ) ≤ v := Nat.floor_le hv0
          have hvj : v < (j : ℝ) + 1 := Nat.lt_floor_add_one v
          have hik : i < k := by exact_mod_cast (show (i : ℝ) < (k : ℝ) by linarith)
          have hjk : j < k := by exact_mod_cast (show (j : ℝ) < (k : ℝ) by linarith)
          have hijk : i + j ≤ k := by
            exact_mod_cast (show ((i + j : ℕ) : ℝ) ≤ (k : ℝ) by push_cast; linarith)
          by_cases heq : i + j = k
          · have hsum_eq : (i : ℝ) + (j : ℝ) = (k : ℝ) := by exact_mod_cast heq
            have hi_pos : 1 ≤ i := by omega
            exact hmem_up (i - 1) j (by omega) hjk (by omega)
              (by rw [Nat.cast_sub hi_pos, Nat.cast_one]; linarith) hjv
              (by rw [Nat.cast_sub hi_pos, Nat.cast_one]; linarith)
          · by_cases hle1 : u + v ≤ (i : ℝ) + (j : ℝ) + 1
            · exact hmem_up i j hik hjk (by omega) hiu hjv hle1
            · have hij2 : i + j + 2 ≤ k := by
                have : i + j + 1 < k := by
                  exact_mod_cast (show ((i + j + 1 : ℕ) : ℝ) < (k : ℝ) by push_cast; linarith)
                omega
              let p : Fin k × Fin k := (⟨i, hik⟩, ⟨j, hjk⟩)
              refine Set.mem_biUnion
                (List.mem_append_right _ (List.mem_map_of_mem ((hdn_mem p).mpr hij2))) ?_
              rw [mem_tri]
              refine ⟨(u - i) + (v - j) - 1, 1 - (u - i), 1 - (v - j),
                by linarith, by linarith, by linarith, by ring, ?_⟩
              rw [hpt_eq]
              simp only [dnTri, p, gridPt, Nat.cast_add, Nat.cast_one, add_div]; module
private lemma ct_any {a b c : Plane} {r : ℝ} (hnd : cross a b c ≠ 0)
    (hr : 0 < r) (hrd : r ≤ Metric.diam (tri a b c)) :
    ∃ L : List (Plane × Plane × Plane),
      1 ≤ L.length ∧
      L.length ≤ 11 * Nat.ceil (Metric.diam (tri a b c) / (2 * r)) ^ 2 ∧
      TriCut (tri a b c) r L := by
  set d := Metric.diam (tri a b c)
  have hd_pos : 0 < d := lt_of_lt_of_le hr hrd
  set k : ℕ := Nat.ceil (d / (2 * r))
  have hk_pos : 0 < k := Nat.ceil_pos.mpr (div_pos hd_pos (by positivity))
  have hk1 : 1 ≤ k := hk_pos; have hkr_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hlo : (d / (k : ℝ)) / 2 ≤ r := by
    have hceil : d / (2 * r) ≤ (k : ℝ) := Nat.le_ceil _
    rw [div_div, div_le_iff₀ (mul_pos hkr_pos two_pos)]
    linarith [(div_le_iff₀ (mul_pos two_pos hr)).mp hceil]
  have hhi : r ≤ d / (k : ℝ) := by
    by_cases hk_eq : k = 1
    · rw [hk_eq]; simpa using hrd
    · have hk2 : 2 ≤ k := by omega
      have hlt : ((k - 1 : ℕ) : ℝ) < d / (2 * r) := Nat.lt_ceil.mp (show k - 1 < k by omega)
      rw [Nat.cast_sub hk1, Nat.cast_one, lt_div_iff₀ (mul_pos two_pos hr)] at hlt
      have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      rw [le_div_iff₀ hkr_pos]; nlinarith
  obtain ⟨G, hG1, hG2, _, hGnd, hGd, hGpw, hGu⟩ := cut_grd hnd hk1
  have hsub : ∀ i : Fin G.length,
      ∃ S : List (Plane × Plane × Plane),
        1 ≤ S.length ∧ S.length ≤ 11 ∧
        TriCut (tri (G.get i).1 (G.get i).2.1 (G.get i).2.2) r S := fun i => by
    have hi := List.get_mem G i; have hdi := hGd _ hi
    exact cut_tri_half (hGnd _ hi) (by rw [hdi]; exact hlo) (by rw [hdi]; exact hhi)
  choose S hS1 hS2 hS using hsub
  have hpw : Pairwise (fun i j : Fin G.length =>
      Disjoint (interior (tri (G.get i).1 (G.get i).2.1 (G.get i).2.2))
        (interior (tri (G.get j).1 (G.get j).2.1 (G.get j).2.2))) := fun i j hij => by
    rcases lt_or_gt_of_ne hij with h | h
    · exact List.pairwise_iff_get.mp hGpw i j h
    · exact (List.pairwise_iff_get.mp hGpw j i h).symm
  have hunion : (⋃ i : Fin G.length, tri (G.get i).1 (G.get i).2.1 (G.get i).2.2) = tri a b c := by
    rw [← hGu]; ext x; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i, hx⟩ => ⟨G.get i, List.get_mem G i, hx⟩,
      fun ⟨t, ht, hx⟩ => by obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ht; exact ⟨i, hx⟩⟩
  have hall := (TriCut.biUnion_fin hr hS hpw).cg_s hunion
  let L := (List.finRange G.length).flatMap S
  have hlen_hi : L.length ≤ 11 * k ^ 2 := by
    have h1 : ∀ l : List (Fin G.length), (l.flatMap S).length ≤ 11 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons i tl ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have := hS2 i; omega
    calc L.length ≤ 11 * (List.finRange G.length).length := h1 _
      _ = 11 * G.length := by rw [List.length_finRange]
      _ ≤ 11 * k ^ 2 := Nat.mul_le_mul_left 11 hG2
  have hlen_lo : 1 ≤ L.length := by
    let i0 : Fin G.length := ⟨0, by omega⟩
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil (S i0) (List.ne_nil_of_length_pos (hS1 i0))
    exact List.length_pos_of_mem (List.mem_flatMap.mpr ⟨i0, List.mem_finRange i0, ht⟩)
  exact ⟨L, hlen_lo, hlen_hi, hall⟩
private lemma ct_stp {a b c : Plane} {r : ℝ} (hnd : cross a b c ≠ 0) (hr : 0 < r)
    (hab1 : r ≤ dist a b) (hab2 : dist a b ^ 2 ≤ (5 / 4) * r ^ 2)
    (hac1 : r ≤ dist a c) (hac2 : dist a c ^ 2 ≤ (5 / 4) * r ^ 2) (hbc : dist b c ≤ r / 2) :
    ∃ L : List (Plane × Plane × Plane),
      1 ≤ L.length ∧ L.length ≤ 4 ∧ TriCut (tri a b c) r L := by
  have hordered : ∀ u v : Plane, cross a u v ≠ 0 →
      r ≤ dist a v → dist a v ≤ dist a u → dist a u ^ 2 ≤ (5 / 4) * r ^ 2 →
      dist u v ≤ r / 2 →
      ∃ L, 1 ≤ L.length ∧ L.length ≤ 4 ∧ TriCut (tri a u v) r L := by
    intro u v hcr hav1 hav_le hau2 huv
    have hau32 : dist a u < (3 / 2) * r := by nlinarith [dist_nonneg (x := a) (y := u)]
    have hav32 : dist a v < (3 / 2) * r := lt_of_le_of_lt hav_le hau32
    by_cases heq1 : dist a u = r
    · have hd : Metric.diam (tri a u v) = r := by
        rw [dm_tr, heq1, dist_comm v a]; exact max_eq_left (max_le (by linarith) (by linarith))
      exact ⟨[(a, u, v)], le_rfl, by norm_num, TriCut.single hr hcr hd⟩
    · have hau_gt : r < dist a u := lt_of_le_of_ne (le_trans hav1 hav_le) (Ne.symm heq1)
      by_cases heq2 : dist a v = r
      · obtain ⟨L, h1, h2, hL⟩ := cut_tri_1eq
          (show cross v a u ≠ 0 by rwa [← cr_cyc v a u]) hr
          (by linarith) (by rw [dist_comm]; exact heq2) (by linarith)
        exact ⟨L, h1, le_trans h2 (by norm_num), hL.cg_s (tr_cy v a u).symm⟩
      · have hav_gt : r < dist a v := lt_of_le_of_ne hav1 (Ne.symm heq2)
        have hau_pos : 0 < dist a u := lt_trans hr hau_gt
        have hav_pos : 0 < dist a v := lt_trans hr hav_gt
        have hcos : dist a u * dist a v < dist a u ^ 2 + dist a v ^ 2 - dist u v ^ 2 := by
          nlinarith [sq_nonneg (dist a u - dist a v), dist_nonneg (x := u) (y := v)]
        let sp : ℝ := r / dist a u; let sq_t : ℝ := r / dist a v
        have hsp0 : 0 < sp := div_pos hr hau_pos
        have hsp1 : sp < 1 := (div_lt_one hau_pos).mpr hau_gt
        have hsq0 : 0 < sq_t := div_pos hr hav_pos
        have hsq1 : sq_t < 1 := (div_lt_one hav_pos).mpr hav_gt
        let p := lerp a u sp; let q := lerp a v sq_t
        have hap : dist a p = r := by
          rw [dl_l a u hsp0.le]; exact div_mul_cancel₀ r hau_pos.ne'
        have hpu : dist p u = dist a u - r := by
          have := hau_pos.ne'; rw [dl_r a u hsp1.le]; simp only [sp]; field_simp
        have hqv : dist q v = dist a v - r := by
          have := hav_pos.ne'; rw [dl_r a v hsq1.le]; simp only [sq_t]; field_simp
        have hpq_le : ∀ t : ℝ, 0 < t → t ≤ sq_t → dist p (lerp a v t) ≤ r := by
          intro t ht0 htle
          have htr : t * dist a v ≤ r :=
            le_trans (mul_le_mul_of_nonneg_right htle hav_pos.le) (div_mul_cancel₀ r hav_pos.ne').le
          have hdsq : dist p (lerp a v t) ^ 2 ≤ r ^ 2 := by
            rw [dist_sq_lerp_lerp]
            have h1 : sp * dist a u = r := div_mul_cancel₀ r hau_pos.ne'
            have h2 : sp ^ 2 * dist a u ^ 2 = r ^ 2 := by
              linear_combination (sp * dist a u + r) * h1
            have h3 := mul_lt_mul_of_pos_left hcos (mul_pos hsp0 ht0)
            have h4 : sp * t * (dist a u * dist a v) = r * (t * dist a v) := by
              calc sp * t * (dist a u * dist a v) = (sp * dist a u) * (t * dist a v) := by ring
                _ = r * (t * dist a v) := by rw [h1]
            linarith [show t ^ 2 * dist a v ^ 2 ≤ r * (t * dist a v) by
              rw [← mul_pow, sq]; exact mul_le_mul_of_nonneg_right htr (mul_pos ht0 hav_pos).le]
          exact (sq_le_sq₀ dist_nonneg hr.le).mp hdsq
        have huq_lt : dist u q < r := by
          have htri := dist_triangle u v q; rw [dist_comm v q, hqv] at htri; linarith
        obtain ⟨w, hw0, hw1, hux⟩ := ldist_eq huq_lt (by rw [dist_comm]; exact hau_gt)
        let tx : ℝ := (1 - w) * sq_t; have htx0 : 0 < tx := mul_pos (by linarith) hsq0
        have htx_lt : tx < sq_t := mul_lt_of_lt_one_left hsq0 (by linarith)
        have htx1 : tx < 1 := lt_trans htx_lt hsq1
        have hxeq : lerp q a w = lerp a v tx := by simp only [q, tx, lerp]; module
        let x := lerp a v tx; rw [hxeq] at hux
        have hav_nd : cross a v u ≠ 0 := by rw [cs12]; exact neg_ne_zero.mpr hcr
        obtain ⟨hc1, _, hdisj1, hunion1⟩ := sp_t hav_nd htx0 htx1
        have hxv : dist x v < 2 * r := by
          rw [dl_r a v htx1.le]; exact (mul_le_of_le_one_left dist_nonneg (by linarith)).trans_lt
            (by linarith)
        obtain ⟨L2, hL2a, hL2b, hL2⟩ := cut_tri_1eq
          (show cross u x v ≠ 0 by rwa [← cr_cyc u x v]) hr hxv hux
          (by rw [dist_comm]; linarith)
        have haux_nd : cross a u x ≠ 0 := by rw [cs12]; exact neg_ne_zero.mpr hc1
        obtain ⟨hc3, hc4, hdisj3, hunion3⟩ := sp_t haux_nd hsp0 hsp1
        have hpx : dist p x ≤ r := hpq_le tx htx0 htx_lt.le
        have hax : dist a x ≤ r := by
          rw [dl_l a v htx0.le]
          exact le_trans (mul_le_mul_of_nonneg_right htx_lt.le hav_pos.le)
            (div_mul_cancel₀ r hav_pos.ne').le
        have hd_apx : Metric.diam (tri a p x) = r := by
          rw [dm_tr, hap, dist_comm x a]; exact max_eq_left (max_le hpx hax)
        have hd_pux : Metric.diam (tri p u x) = r := by
          rw [dm_tr, hpu, hux, dist_comm x p]
          exact le_antisymm (max_le (by linarith) (max_le le_rfl hpx))
            (le_trans (le_max_left _ _) (le_max_right _ _))
        have hsub1 := ((TriCut.single hr hc3 hd_apx).append
          (TriCut.single hr hc4 hd_pux) hdisj3).cg_s
            (hunion3.trans (tri_p12 a x u))
        have hall := (hsub1.append (hL2.cg_s (tr_cy u x v).symm)
          hdisj1).cg_s (hunion1.trans (tri_p12 a u v))
        exact ⟨_, by simp only [List.length_append, List.length_singleton]; omega,
          by simp only [List.length_append, List.length_singleton]; omega, hall⟩
  rcases le_total (dist a c) (dist a b) with h | h
  · exact hordered b c hnd hac1 h hab2 hbc
  · obtain ⟨L, h1, h2, hL⟩ := hordered c b
      (by rw [cs12]; exact neg_ne_zero.mpr hnd) hab1 h hac2 (by rwa [dist_comm])
    exact ⟨L, h1, h2, hL.cg_s (tri_p12 a b c)⟩

/-! ### Module 3: Strictly convex `n`-gons, CCW ordering, fan decompositions, and fat bound -/
private def iCW {n : ℕ} (v : Fin n → Plane) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → 0 < cross (v i) (v j) (v k)
private lemma f4_01 : (0 : Fin 4) < 1 := Nat.zero_lt_one
private lemma f4_02 : (0 : Fin 4) < 2 := Nat.zero_lt_succ 1
private lemma f4_12 : (1 : Fin 4) < 2 := Nat.lt_succ_self 1
private lemma f4_13 : (1 : Fin 4) < 3 := Nat.succ_lt_succ (Nat.zero_lt_succ 1)
private lemma f4_23 : (2 : Fin 4) < 3 := Nat.lt_succ_self 2
private lemma f4c (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  rcases i with ⟨_ | _ | _ | _ | k, h⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))
  · omega
private def cNx {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩
private lemma cN_ne {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : cNx i ≠ i := by
  intro h
  have h1 : (i.1 + 1) % n = i.1 := congrArg Fin.val h
  by_cases hlt : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at h1; omega
  · rw [show i.1 + 1 = n by omega, Nat.mod_self] at h1; omega
private lemma cw_ij {n : ℕ} (hn : 3 ≤ n) {v : Fin n → Plane} (hv : iCW v) :
    Function.Injective v := by
  intro i j hij
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  by_cases hj : j.1 + 1 < n
  · let k : Fin n := ⟨j.1 + 1, hj⟩
    have := hv i j k hlt (Nat.lt_succ_self j.1)
    rw [hij] at this; have hz : cross (v j) (v j) (v k) = 0 := cz0 _ _
    linarith
  · by_cases hi : 0 < i.1
    · let k : Fin n := ⟨0, by omega⟩
      have := hv k i j hi hlt
      rw [hij] at this; have hz : cross (v k) (v j) (v j) = 0 := cz2 _ _
      linarith
    · let k : Fin n := ⟨1, by omega⟩
      have := hv i k j (show i.1 < 1 by omega) (show 1 < j.1 by omega)
      rw [hij] at this; have hz : cross (v j) (v k) (v j) = 0 := cz1 _ _
      linarith
private lemma cw_ep {n : ℕ} (hn : 3 ≤ n) {v : Fin n → Plane} (hv : iCW v)
    (i k : Fin n) (hki : k ≠ i) (hkn : k ≠ cNx i) :
    0 < cross (v i) (v (cNx i)) (v k) := by
  by_cases hlt : i.1 + 1 < n
  · have hnxt : (cNx i).1 = i.1 + 1 := Nat.mod_eq_of_lt hlt
    have hin : i < cNx i := by change i.1 < _; omega
    by_cases hki_lt : k < i
    · rw [cr_cyc]; exact hv k i (cNx i) hki_lt hin
    · have : cNx i < k := by
        change (cNx i).1 < k.1
        have : k.1 ≠ i.1 := fun e => hki (Fin.ext e)
        have : k.1 ≠ (cNx i).1 := fun e => hkn (Fin.ext e)
        omega
      exact hv i (cNx i) k hin this
  · have hnxt : cNx i = ⟨0, by omega⟩ := by
      ext; dsimp [cNx]; rw [show i.1 + 1 = n by omega, Nat.mod_self]
    rw [hnxt, ← cr_cyc]
    have hk0 : (⟨0, by omega⟩ : Fin n) < k := by
      change 0 < k.1
      have : k.1 ≠ 0 := fun e => hkn (by rw [hnxt]; exact Fin.ext e)
      omega
    have hki' : k < i := by change k.1 < i.1; have : k.1 ≠ i.1 := fun e => hki (Fin.ext e); omega
    exact hv ⟨0, by omega⟩ k i hk0 hki'
private lemma cw_r {n : ℕ} (hn : 3 ≤ n) {v : Fin n → Plane} (hv : iCW v)
    (s : ℕ) : iCW (fun i : Fin n => v ⟨(i.1 + s) % n, Nat.mod_lt _ (by omega)⟩) := by
  have hstep : ∀ w : Fin n → Plane, iCW w →
      iCW (fun i : Fin n => w ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
    intro w hw i j k hij hjk; change i.1 < j.1 at hij; change j.1 < k.1 at hjk
    by_cases hkn : k.1 + 1 < n
    · have hi : (i.1 + 1) % n = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hj : (j.1 + 1) % n = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hk : (k.1 + 1) % n = k.1 + 1 := Nat.mod_eq_of_lt hkn
      exact hw ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
        ⟨(j.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
        ⟨(k.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
        (by change (i.1 + 1) % n < (j.1 + 1) % n; omega)
        (by change (j.1 + 1) % n < (k.1 + 1) % n; omega)
    · have hi : (i.1 + 1) % n = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hj : (j.1 + 1) % n = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have hk : (k.1 + 1) % n = 0 := by rw [show k.1 + 1 = n by omega, Nat.mod_self]
      rw [cr_cyc]
      exact hw ⟨(k.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
        ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
        ⟨(j.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
        (by change (k.1 + 1) % n < (i.1 + 1) % n; omega)
        (by change (i.1 + 1) % n < (j.1 + 1) % n; omega)
  induction s with
  | zero =>
    have heq : (fun i : Fin n => v ⟨(i.1 + 0) % n, Nat.mod_lt _ (by omega)⟩) = v := by
      funext i; congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.2)
    rwa [heq]
  | succ s ih =>
    have heq : (fun i : Fin n => v ⟨(i.1 + (s + 1)) % n, Nat.mod_lt _ (by omega)⟩) =
        (fun i : Fin n => v ⟨((i.1 + 1) % n + s) % n, Nat.mod_lt _ (by omega)⟩) := by
      funext i; congr 1; apply Fin.ext; dsimp
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 s]
    rw [heq]; exact hstep _ ih
private noncomputable def insOne {α : Type*} (r : α → α → Prop) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => @ite _ (r x y) (Classical.propDecidable _) (x :: y :: ys) (y :: insOne r x ys)
private noncomputable def insSort {α : Type*} (r : α → α → Prop) : List α → List α
  | [] => []
  | x :: xs => insOne r x (insSort r xs)
private lemma mem_insOne {α : Type*} (r : α → α → Prop) (x z : α) (l : List α) :
    z ∈ insOne r x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insOne]
  | cons y ys ih =>
    simp only [insOne]
    by_cases h : r x y
    · rw [if_pos h]; simp
    · rw [if_neg h]; simp [ih, or_left_comm]
private lemma length_insOne {α : Type*} (r : α → α → Prop) (x : α) (l : List α) :
    (insOne r x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [insOne]
    by_cases h : r x y
    · rw [if_pos h]; rfl
    · rw [if_neg h]; simp [ih]
private lemma nodup_insOne {α : Type*} (r : α → α → Prop) {x : α} {l : List α}
    (hx : x ∉ l) (hl : l.Nodup) : (insOne r x l).Nodup := by
  induction l with
  | nil => exact List.nodup_singleton x
  | cons y ys ih =>
    rw [List.nodup_cons] at hl
    have hxne : x ≠ y := fun e => hx (by simp [e])
    have hxys : x ∉ ys := fun m => hx (List.mem_cons_of_mem y m)
    simp only [insOne]
    by_cases h : r x y
    · rw [if_pos h]; exact List.nodup_cons.mpr ⟨hx, List.nodup_cons.mpr hl⟩
    · rw [if_neg h]; refine List.nodup_cons.mpr ⟨?_, ih hxys hl.2⟩
      rw [mem_insOne]; rintro (rfl | m)
      · exact hxne.symm rfl
      · exact hl.1 m
private lemma pairwise_insOne {α : Type*} {S : Set α} {r : α → α → Prop}
    (htrans : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, r a b → r b c → r a c)
    (htotal : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r a b ∨ r b a)
    {x : α} {l : List α} (hxS : x ∈ S) (hlS : ∀ z ∈ l, z ∈ S)
    (hx : x ∉ l) (hl : l.Pairwise r) : (insOne r x l).Pairwise r := by
  induction l with
  | nil => exact List.pairwise_singleton r x
  | cons y ys ih =>
    rw [List.pairwise_cons] at hl
    have hyS : y ∈ S := hlS y (List.mem_cons_self ..)
    have hysS : ∀ z ∈ ys, z ∈ S := fun z hz => hlS z (List.mem_cons_of_mem y hz)
    have hxne : x ≠ y := fun e => hx (by simp [e])
    have hxys : x ∉ ys := fun m => hx (List.mem_cons_of_mem y m)
    simp only [insOne]
    by_cases h : r x y
    · rw [if_pos h]; refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr hl⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact h
      · exact htrans x hxS y hyS z (hysS z hzy) h (hl.1 z hzy)
    · rw [if_neg h]
      have hyx : r y x := (htotal x hxS y hyS hxne).resolve_left h
      refine List.pairwise_cons.mpr ⟨?_, ih hysS hxys hl.2⟩
      intro z hz; rw [mem_insOne] at hz
      rcases hz with rfl | hzy
      · exact hyx
      · exact hl.1 z hzy
private lemma insSort_spec {α : Type*} {S : Set α} {r : α → α → Prop}
    (htrans : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, r a b → r b c → r a c)
    (htotal : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r a b ∨ r b a)
    {l : List α} (hlS : ∀ z ∈ l, z ∈ S) (hnd : l.Nodup) : (insSort r l).length = l.length ∧
    (∀ z, z ∈ insSort r l ↔ z ∈ l) ∧ (insSort r l).Nodup ∧ (insSort r l).Pairwise r := by
  induction l with
  | nil => simp [insSort]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hxS := hlS x (List.mem_cons_self ..)
    obtain ⟨hlen, hmem, hnd', hpw'⟩ := ih (fun z hz => hlS z (List.mem_cons_of_mem x hz)) hnd.2
    have hxn : x ∉ insSort r xs := fun m => hnd.1 ((hmem x).mp m)
    have hS' : ∀ z ∈ insSort r xs, z ∈ S := fun z hz =>
      hlS z (List.mem_cons_of_mem x ((hmem z).mp hz))
    exact ⟨by simp [insSort, length_insOne, hlen],
      fun z => by simp [insSort, mem_insOne, hmem],
      nodup_insOne r hxn hnd',
      pairwise_insOne htrans htotal hxS hS' hxn hpw'⟩
private lemma cw_ng {n : ℕ} (hn : 3 ≤ n) {P : Set Plane}
    (hP : IsConvexNGon n P) :
    ∃ v : Fin n → Plane, iCW v ∧ P = convexHull ℝ (Set.range v) := by
  obtain ⟨V, hcard, hstr, rfl⟩ := hP; have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
  have hnc : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a ≠ b → b ≠ c → a ≠ c → cross a b c ≠ 0 := by
    intro a ha b hb c hc hab hbc hac hcr
    have hseg : ∀ u v w : Plane, u ∈ V → v ∈ V → w ∈ V → u ≠ v → v ≠ w → u ≠ w →
        w ∈ segment ℝ u v → False := fun u v w hu hv hw _ hvw huw hmem =>
      hstr w hw (by
        rw [← convexHull_pair u v] at hmem; refine convexHull_mono ?_ hmem
        intro z hz; rcases Set.mem_insert_iff.mp hz with rfl | hz'
        · exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨huw, hu⟩)
        · rw [Set.mem_singleton_iff.mp hz']
          exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hvw, hv⟩))
    have ht : ∃ t : ℝ, c = (1 - t) • a + t • b := by
      by_cases hdx : px b ≠ px a
      · refine ⟨(px c - px a) / (px b - px a), pt_ext ?_ ?_⟩
        · simp only [px_add, px_smul]; field_simp; ring
        · have : px b - px a ≠ 0 := sub_ne_zero.mpr hdx
          have hcy : (py c - py a) * (px b - px a) = (px c - px a) * (py b - py a) := by
            unfold cross at hcr; linarith
          simp only [py_add, py_smul]; field_simp; linarith
      · have hxa : px b = px a := not_ne_iff.mp hdx
        have hdy : py b - py a ≠ 0 := sub_ne_zero.mpr fun hya => hab (pt_ext hxa.symm hya.symm)
        have hxc : px c = px a := by
          have : (py b - py a) * (px c - px a) = 0 :=
            by unfold cross at hcr; rw [hxa] at hcr; linarith
          linarith [(mul_eq_zero.mp this).resolve_left hdy]
        refine ⟨(py c - py a) / (py b - py a), pt_ext ?_ ?_⟩
        · simp only [px_add, px_smul, hxa, hxc]; ring
        · simp only [py_add, py_smul]; field_simp; ring
    obtain ⟨t, hceq⟩ := ht
    by_cases ht0 : t < 0
    · have h1 : 1 - t ≠ 0 := by linarith
      have h2 : t - 1 ≠ 0 := by linarith
      have haeq : a = (t / (t - 1)) • b + (1 / (1 - t)) • c := by
        rw [hceq]; apply pt_ext <;>
          simp only [px_add, py_add, px_smul, py_smul] <;> field_simp <;> ring
      exact hseg b c a hb hc ha hbc hac.symm hab.symm
        ⟨t / (t - 1), 1 / (1 - t), div_nonneg_of_nonpos ht0.le (by linarith),
          div_nonneg zero_le_one (by linarith), by field_simp; ring, haeq.symm⟩
    · by_cases ht1 : t ≤ 1
      · exact hseg a b c ha hb hc hab hbc hac
          ⟨1 - t, t, by linarith, by linarith, by ring, hceq.symm⟩
      · have h1 : t ≠ 0 := by linarith
        have hbeq : b = ((t - 1) / t) • a + (1 / t) • c := by
          rw [hceq]; apply pt_ext <;>
            simp only [px_add, py_add, px_smul, py_smul] <;> field_simp <;> ring
        have ht_pos : 0 < t := by linarith
        have ht1_pos : 0 < t - 1 := by linarith
        exact hseg a c b ha hc hb hac hbc.symm hab
          ⟨(t - 1) / t, 1 / t, by positivity, by positivity, by field_simp; ring, hbeq.symm⟩
  have hex_min : ∀ S : Finset Plane, S.Nonempty →
      ∃ v₀ ∈ S, ∀ w ∈ S, w ≠ v₀ → py v₀ < py w ∨ (py v₀ = py w ∧ px v₀ < px w) := by
    intro S; refine Finset.induction_on S (by simp) fun x T hx ih _ => ?_
    by_cases hT : T.Nonempty
    · obtain ⟨v₀, hv₀, hmin⟩ := ih hT
      have hne : x ≠ v₀ := fun e => hx (e ▸ hv₀)
      have hcmp : (py x < py v₀ ∨ (py x = py v₀ ∧ px x < px v₀)) ∨
          (py v₀ < py x ∨ (py v₀ = py x ∧ px v₀ < px x)) := by
        rcases lt_trichotomy (py x) (py v₀) with h | h | h
        · exact Or.inl (Or.inl h)
        · rcases lt_trichotomy (px x) (px v₀) with h2 | h2 | h2
          · exact Or.inl (Or.inr ⟨h, h2⟩)
          · exact False.elim (hne (pt_ext h2 h))
          · exact Or.inr (Or.inr ⟨h.symm, h2⟩)
        · exact Or.inr (Or.inl h)
      rcases hcmp with hc | hc
      · refine ⟨x, Finset.mem_insert_self x T, fun w hw hwx => ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hwT
        · exact False.elim (hwx rfl)
        · by_cases hwv : w = v₀
          · subst hwv; exact hc
          · rcases hc with h1 | ⟨h1, h2⟩ <;> rcases hmin w hwT hwv with h3 | ⟨h3, h4⟩
            · exact Or.inl (by linarith)
            · exact Or.inl (by linarith)
            · exact Or.inl (by linarith)
            · exact Or.inr ⟨by linarith, by linarith⟩
      · refine ⟨v₀, Finset.mem_insert_of_mem hv₀, fun w hw hwv => ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hwT
        · exact hc
        · exact hmin w hwT hwv
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
      exact ⟨x, Finset.mem_singleton_self x, fun w hw hwx =>
        False.elim (hwx (Finset.mem_singleton.mp hw))⟩
  obtain ⟨v₀, hv₀, hmin⟩ := hex_min V hVne; let S : Set Plane := (V.erase v₀ : Set Plane)
  let r (p q : Plane) : Prop := 0 < cross v₀ p q
  have htrans : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, r a b → r b c → r a c := by
    intro a ha b hb c hc hab hbc
    obtain ⟨hane, haV⟩ := Finset.mem_erase.mp ha; obtain ⟨hbne, hbV⟩ := Finset.mem_erase.mp hb
    obtain ⟨hcne, hcV⟩ := Finset.mem_erase.mp hc
    have hya : 0 ≤ py a - py v₀ := by rcases hmin a haV hane with h | ⟨h, _⟩ <;> linarith
    have hyb : 0 < py b - py v₀ := by
      rcases hmin b hbV hbne with h | ⟨h, hxb⟩
      · linarith
      · exfalso; change 0 < cross v₀ a b at hab; unfold cross at hab
        rw [h] at hab; linarith [mul_nonneg (show 0 ≤ py a - py b by linarith) (sub_pos.mpr hxb).le]
    have hyc_pos : 0 < py c - py v₀ := by
      rcases hmin c hcV hcne with h | ⟨h, hxc⟩
      · linarith
      · exfalso; change 0 < cross v₀ b c at hbc; unfold cross at hbc
        rw [h] at hbc; linarith [mul_pos (show 0 < py b - py c by linarith) (sub_pos.mpr hxc)]
    have hid : (py b - py v₀) * cross v₀ a c =
        (py a - py v₀) * cross v₀ b c + (py c - py v₀) * cross v₀ a b := by unfold cross; ring
    exact pos_of_mul_pos_right (by linarith [mul_nonneg hya hbc.le, mul_pos hyc_pos hab]) hyb.le
  have htotal : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r a b ∨ r b a := by
    intro a ha b hb hab
    obtain ⟨hane, haV⟩ := Finset.mem_erase.mp ha; obtain ⟨hbne, hbV⟩ := Finset.mem_erase.mp hb
    rcases lt_or_gt_of_ne (hnc v₀ hv₀ a haV b hbV hane.symm hab hbne.symm) with h | h
    · exact Or.inr (by change 0 < cross v₀ b a; rw [cs12]; linarith)
    · exact Or.inl h
  let l₀ : List Plane := (V.erase v₀).toList; have hl₀_nd : l₀.Nodup := Finset.nodup_toList _
  have hl₀_mem : ∀ z, z ∈ l₀ ↔ z ∈ V.erase v₀ := fun _ => Finset.mem_toList
  have hl₀_len : l₀.length = n - 1 := by
    dsimp [l₀]; rw [Finset.length_toList, Finset.card_erase_of_mem hv₀, hcard]
  obtain ⟨hlen, hmem, hnd, hpw⟩ :=
    insSort_spec htrans htotal (fun z hz => (hl₀_mem z).mp hz) hl₀_nd
  let L : List Plane := v₀ :: insSort r l₀
  have hL_len : L.length = n := by simp [L, hlen, hl₀_len]; omega
  let v (i : Fin n) : Plane := L.get (i.cast hL_len.symm)
  have hrange : Set.range v = (V : Set Plane) := by
    ext z; simp only [v, Set.mem_range, Finset.mem_coe]; constructor
    · rintro ⟨i, rfl⟩
      have hgm : L.get (i.cast hL_len.symm) ∈ L := List.get_mem L (i.cast hL_len.symm)
      rcases List.mem_cons.mp hgm with heq | hz'
      · exact heq ▸ hv₀
      · exact (Finset.mem_erase.mp ((hl₀_mem _).mp ((hmem _).mp hz'))).2
    · intro hz
      have hzL : z ∈ L := by
        by_cases hzv : z = v₀
        · subst hzv; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem v₀
            ((hmem z).mpr ((hl₀_mem z).mpr (Finset.mem_erase.mpr ⟨hzv, hz⟩)))
      obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hzL; exact ⟨idx.cast hL_len, rfl⟩
  have hv0 : v ⟨0, by omega⟩ = v₀ := rfl
  have hv_succ : ∀ (i : Fin n) (hi : 0 < i.1),
      v i = (insSort r l₀).get ⟨i.1 - 1, by rw [hlen, hl₀_len]; omega⟩ := fun ⟨m, hm⟩ hi => by
    cases m with | zero => exact False.elim (Nat.lt_irrefl 0 hi) | succ m => rfl
  have hv_ord0 : ∀ j k : Fin n, 0 < j.1 → j < k → 0 < cross v₀ (v j) (v k) := by
    intro j k hj hjk; rw [hv_succ j hj, hv_succ k (by change j.1 < k.1 at hjk; omega)]
    exact List.pairwise_iff_get.mp hpw ⟨j.1 - 1, by omega⟩ ⟨k.1 - 1, by omega⟩
      (show j.1 - 1 < k.1 - 1 by change j.1 < k.1 at hjk; omega)
  have hL_nd : L.Nodup := List.nodup_cons.mpr
    ⟨fun m => (Finset.mem_erase.mp ((hl₀_mem v₀).mp ((hmem v₀).mp m))).1 rfl, hnd⟩
  have hv_inj : Function.Injective v := fun i j hij => by
    have h1 : i.cast hL_len.symm = j.cast hL_len.symm :=
      (List.nodup_iff_injective_get (l := L)).mp hL_nd hij
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  have hv_mem : ∀ i : Fin n, v i ∈ V := fun i => by
    have : v i ∈ Set.range v := ⟨i, rfl⟩; rwa [hrange, Finset.mem_coe] at this
  refine ⟨v, ?_, by rw [hrange]⟩
  intro i j k hij hjk
  by_cases hi0 : i.1 = 0
  · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hieq, hv0]; exact hv_ord0 j k (by change i.1 < j.1 at hij; omega) hjk
  · have hi_pos : 0 < i.1 := by omega
    have hj_pos : 0 < j.1 := lt_trans hi_pos hij; have cij := hv_ord0 i j hi_pos hij
    have cjk := hv_ord0 j k hj_pos hjk; have cik := hv_ord0 i k hi_pos (lt_trans hij hjk)
    have hcr_ne := hnc (v i) (hv_mem i) (v j) (hv_mem j) (v k) (hv_mem k)
      (fun e => hij.ne (hv_inj e)) (fun e => hjk.ne (hv_inj e))
      (fun e => (lt_trans hij hjk).ne (hv_inj e))
    rcases lt_or_gt_of_ne hcr_ne with hneg | hpos
    · exfalso
      have hmem_t : v j ∈ tri v₀ (v i) (v k) := by
        rw [mt_pos cik]
        exact ⟨by rw [cs12]; linarith, by rw [← cr_cyc]; linarith, cij.le⟩
      refine hstr (v j) (hv_mem j) (convexHull_mono ?_ hmem_t)
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨fun e => hj_pos.ne' (congrArg Fin.val (hv_inj (e.symm.trans hv0.symm))), hv₀⟩)
      · exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun e => hij.ne (hv_inj e), hv_mem i⟩)
      · exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun e => hjk.ne' (hv_inj e), hv_mem k⟩)
    · exact hpos
private lemma convex_halfplane_ge (a b : Plane) : Convex ℝ {p : Plane | 0 ≤ cross a b p} := by
  intro x hx y hy s t hs ht hst; change 0 ≤ cross a b (s • x + t • y)
  have heq : cross a b (s • x + t • y) = s * cross a b x + t * cross a b y := by
    rw [show t = 1 - s by linarith]
    unfold cross; simp only [px_add, py_add, px_smul, py_smul]; ring
  rw [heq]; exact add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy)
private lemma ng_c {n : ℕ} (hn : 3 ≤ n) {v : Fin n → Plane}
    (hv : iCW v) : IsConvexNGon n (convexHull ℝ (Set.range v)) := by
  have hinj := cw_ij hn hv; let V : Finset Plane := Finset.univ.image v
  have hcoe : (V : Set Plane) = Set.range v := by simp [V]
  refine ⟨V, by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin], ?_, hcoe.symm ▸ rfl⟩
  intro w hw hmem
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
  let prev : Fin n := ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  let nxt : Fin n := cNx i
  have hprev_nxt : cNx prev = i := by
    ext; dsimp [cNx, prev]
    rw [Nat.mod_add_mod, show i.1 + n - 1 + 1 = i.1 + n by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt i.2
  have hneg : cross (v prev) (v nxt) (v i) < 0 := by
    have := cw_ep hn hv prev nxt
      (fun e => by
        have h1 : (i.1 + n - 1) % n = (i.1 + 1) % n := (congrArg Fin.val e).symm
        by_cases hi0 : i.1 = 0
        · simp only [hi0, zero_add] at h1
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
        · have hp : (i.1 + n - 1) % n = i.1 - 1 := by
            rw [show i.1 + n - 1 = (i.1 - 1) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [hp] at h1
          by_cases hi1 : i.1 + 1 < n
          · rw [Nat.mod_eq_of_lt hi1] at h1; omega
          · rw [show i.1 + 1 = n by omega, Nat.mod_self] at h1; omega)
      (by rw [hprev_nxt]; exact cN_ne (by omega) i)
    rw [hprev_nxt, cs12] at this; linarith
  have hsub : (V.erase (v i) : Set Plane) ⊆ {p | 0 ≤ cross (v prev) (v nxt) p} := by
    intro z hz
    obtain ⟨hzne, hzV⟩ := Finset.mem_erase.mp hz; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hzV
    have hki : k ≠ i := fun e => hzne (congrArg v e)
    change 0 ≤ cross (v prev) (v nxt) (v k)
    by_cases hkp : k = prev
    · subst hkp; unfold cross; linarith
    · by_cases hkn : k = nxt
      · subst hkn; unfold cross; linarith
      · let s : ℕ := prev.1
        let rot (t : Fin n) : Plane := v ⟨(t.1 + s) % n, Nat.mod_lt _ (by omega)⟩
        have hrot := cw_r hn hv s
        let tk : Fin n := ⟨(k.1 + n - s) % n, Nat.mod_lt _ (by omega)⟩
        have ew0 : rot ⟨0, by omega⟩ = v prev := by
          dsimp [rot, s]; congr 1; apply Fin.ext; dsimp; simp [Nat.mod_eq_of_lt prev.2]
        have ew1 : rot ⟨1, by omega⟩ = v i := by
          dsimp [rot, s, prev]; congr 1; apply Fin.ext; dsimp
          rw [Nat.add_comm 1, Nat.mod_add_mod, show i.1 + n - 1 + 1 = i.1 + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        have ew2 : rot ⟨2, by omega⟩ = v nxt := by
          dsimp [rot, s, nxt, cNx, prev]; congr 1; apply Fin.ext; dsimp
          rw [Nat.add_comm 2, Nat.mod_add_mod, show i.1 + n - 1 + 2 = (i.1 + 1) + n by omega,
            Nat.add_mod_right]
        have ewk : rot tk = v k := by
          dsimp [rot, tk, s]; congr 1; apply Fin.ext; dsimp
          rw [Nat.mod_add_mod, show k.1 + n - prev.1 + prev.1 = k.1 + n by have := prev.2; omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
        have ht0 : tk.1 ≠ 0 := fun e => hkp (hinj (by
          rw [← ewk, ← ew0]; exact congrArg rot (Fin.ext e)))
        have ht1 : tk.1 ≠ 1 := fun e => hki (hinj (by
          rw [← ewk, ← ew1]; exact congrArg rot (Fin.ext e)))
        have ht2 : tk.1 ≠ 2 := fun e => hkn (hinj (by
          rw [← ewk, ← ew2]; exact congrArg rot (Fin.ext e)))
        rw [← ew0, ← ew2, ← ewk]
        exact (hrot ⟨0, by omega⟩ ⟨2, by omega⟩ tk
          (by change 0 < 2; omega) (by change 2 < tk.1; omega)).le
  have : (0 : ℝ) ≤ cross (v prev) (v nxt) (v i) :=
    convexHull_min hsub (convex_halfplane_ge _ _) hmem
  linarith
private lemma cw_mm {n : ℕ} (hn : 3 ≤ n) {v : Fin n → Plane} (hv : iCW v)
    (p : Plane) :
    p ∈ convexHull ℝ (Set.range v) ↔
      ∀ i : Fin n, 0 ≤ cross (v i) (v (cNx i)) p := by
  constructor
  · intro hp i; refine convexHull_min ?_ (convex_halfplane_ge _ _) hp
    rintro _ ⟨k, rfl⟩; change 0 ≤ cross (v i) (v (cNx i)) (v k)
    by_cases hki : k = i
    · subst hki; unfold cross; linarith
    · by_cases hkn : k = cNx i
      · subst hkn; unfold cross; linarith
      · exact (cw_ep hn hv i k hki hkn).le
  · intro hall
    have h0 : 0 ≤ cross (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) p := by
      have := hall ⟨0, by omega⟩
      rwa [show cNx (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ from
        Fin.ext (by dsimp [cNx]; exact Nat.mod_eq_of_lt (by omega))] at this
    have hlast : cross (v ⟨0, by omega⟩) (v ⟨n - 1, by omega⟩) p ≤ 0 := by
      have := hall ⟨n - 1, by omega⟩
      rw [show cNx (⟨n - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ from
        Fin.ext (by dsimp [cNx]; rw [show n - 1 + 1 = n by omega, Nat.mod_self]),
        cs01] at this
      linarith
    have hfind : ∀ m : ℕ, (hm : m + 2 < n) →
        ∃ j : ℕ, ∃ (_ : j + 2 < n),
          0 ≤ cross (v ⟨0, by omega⟩) (v ⟨j + 1, by omega⟩) p ∧
          (j = m ∨ cross (v ⟨0, by omega⟩) (v ⟨j + 2, by omega⟩) p ≤ 0) := by
      intro m; induction m with
      | zero => intro hm; exact ⟨0, hm, h0, Or.inl rfl⟩
      | succ m ih =>
        intro hm
        by_cases hc : 0 ≤ cross (v ⟨0, by omega⟩) (v ⟨m + 2, by omega⟩) p
        · exact ⟨m + 1, hm, hc, Or.inl rfl⟩
        · obtain ⟨j, hj, h1, h2⟩ := ih (by omega)
          exact ⟨j, hj, h1, Or.inr (h2.elim (fun e => by subst e; linarith) id)⟩
    obtain ⟨j, hj, hge, hor⟩ := hfind (n - 3) (by omega)
    have hle : cross (v ⟨0, by omega⟩) (v ⟨j + 2, by omega⟩) p ≤ 0 :=
      hor.elim (fun e => by subst e; convert hlast using 3; exact Fin.ext (by dsimp; omega)) id
    have hmid : 0 ≤ cross (v ⟨j + 1, by omega⟩) (v ⟨j + 2, by omega⟩) p := by
      have := hall ⟨j + 1, by omega⟩
      rwa [show cNx (⟨j + 1, by omega⟩ : Fin n) = ⟨j + 2, by omega⟩ from
        Fin.ext (by dsimp [cNx]; exact Nat.mod_eq_of_lt hj)] at this
    have hcr := hv ⟨0, by omega⟩ ⟨j + 1, by omega⟩ ⟨j + 2, by omega⟩
      (show 0 < j + 1 by omega) (show j + 1 < j + 2 by omega)
    have hpt : p ∈ tri (v ⟨0, by omega⟩) (v ⟨j + 1, by omega⟩) (v ⟨j + 2, by omega⟩) := by
      rw [mt_pos hcr]; exact ⟨hmid, by rw [cs01]; linarith, hge⟩
    exact convexHull_mono (by rintro _ (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩) hpt
private lemma ccw_vfan {n : ℕ} (hn : 3 ≤ n) {v : Fin n → Plane} (hv : iCW v) :
    let Δ : Fin (n - 2) → Set Plane := fun j : Fin (n - 2) =>
      tri (v ⟨0, by omega⟩) (v ⟨j.1 + 1, by omega⟩) (v ⟨j.1 + 2, by omega⟩)
    (∀ j : Fin (n - 2),
      0 < cross (v ⟨0, by omega⟩) (v ⟨j.1 + 1, by omega⟩) (v ⟨j.1 + 2, by omega⟩)) ∧
    Pairwise (fun j₁ j₂ => Disjoint (interior (Δ j₁)) (interior (Δ j₂))) ∧
    (⋃ j, Δ j) = convexHull ℝ (Set.range v) := by
  intro Δ
  have hcr : ∀ j : Fin (n - 2),
      0 < cross (v ⟨0, by omega⟩) (v ⟨j.1 + 1, by omega⟩) (v ⟨j.1 + 2, by omega⟩) := fun j =>
    hv ⟨0, by omega⟩ ⟨j.1 + 1, by omega⟩ ⟨j.1 + 2, by omega⟩
      (show 0 < j.1 + 1 by omega) (show j.1 + 1 < j.1 + 2 by omega)
  refine ⟨hcr, ?_, ?_⟩
  · intro j₁ j₂ hne
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    change j₁.1 < j₂.1 at hlt
    refine dj_sp (hcr j₁).ne'
      (u := v ⟨j₁.1 + 2, by omega⟩) (v := v ⟨0, by omega⟩)
      (fun e => by have := congrArg Fin.val (cw_ij hn hv e); dsimp at this; omega)
      (by unfold cross; linarith)
      (by rw [cs01, cs12]; linarith [hcr j₁])
      (by unfold cross; linarith)
      (by unfold cross; linarith)
      (by
        by_cases heq : j₁.1 + 2 = j₂.1 + 1
        · have : v ⟨j₂.1 + 1, by omega⟩ = v ⟨j₁.1 + 2, by omega⟩ := by
            congr 1; exact Fin.ext heq.symm
          rw [this]; unfold cross; linarith
        · rw [cs01]
          linarith [hv ⟨0, by omega⟩ ⟨j₁.1 + 2, by omega⟩ ⟨j₂.1 + 1, by omega⟩
            (by change 0 < j₁.1 + 2; omega) (by change j₁.1 + 2 < j₂.1 + 1; omega)])
      (by
        rw [cs01]
        linarith [hv ⟨0, by omega⟩ ⟨j₁.1 + 2, by omega⟩ ⟨j₂.1 + 2, by omega⟩
          (by change 0 < j₁.1 + 2; omega) (by change j₁.1 + 2 < j₂.1 + 2; omega)])
  · refine Set.Subset.antisymm (Set.iUnion_subset fun j =>
      convexHull_mono (by rintro _ (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩)) ?_
    intro p hp; rw [cw_mm hn hv] at hp
    have h0 : 0 ≤ cross (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) p := by
      have := hp ⟨0, by omega⟩
      rwa [show cNx (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ from
        Fin.ext (by dsimp [cNx]; exact Nat.mod_eq_of_lt (by omega))] at this
    have hlast : cross (v ⟨0, by omega⟩) (v ⟨n - 1, by omega⟩) p ≤ 0 := by
      have := hp ⟨n - 1, by omega⟩
      rw [show cNx (⟨n - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ from
        Fin.ext (by dsimp [cNx]; rw [show n - 1 + 1 = n by omega, Nat.mod_self]),
        cs01] at this
      linarith
    have hfind : ∀ m : ℕ, (hm : m + 2 < n) →
        ∃ j : ℕ, ∃ (_ : j + 2 < n),
          0 ≤ cross (v ⟨0, by omega⟩) (v ⟨j + 1, by omega⟩) p ∧
          (j = m ∨ cross (v ⟨0, by omega⟩) (v ⟨j + 2, by omega⟩) p ≤ 0) := by
      intro m; induction m with
      | zero => intro hm; exact ⟨0, hm, h0, Or.inl rfl⟩
      | succ m ih =>
        intro hm
        by_cases hc : 0 ≤ cross (v ⟨0, by omega⟩) (v ⟨m + 2, by omega⟩) p
        · exact ⟨m + 1, hm, hc, Or.inl rfl⟩
        · obtain ⟨j, hj, h1, h2⟩ := ih (by omega)
          exact ⟨j, hj, h1, Or.inr (h2.elim (fun e => by subst e; linarith) id)⟩
    obtain ⟨j, hj, hge, hor⟩ := hfind (n - 3) (by omega)
    have hle : cross (v ⟨0, by omega⟩) (v ⟨j + 2, by omega⟩) p ≤ 0 :=
      hor.elim (fun e => by subst e; convert hlast using 3; exact Fin.ext (by dsimp; omega)) id
    have hmid : 0 ≤ cross (v ⟨j + 1, by omega⟩) (v ⟨j + 2, by omega⟩) p := by
      have := hp ⟨j + 1, by omega⟩
      rwa [show cNx (⟨j + 1, by omega⟩ : Fin n) = ⟨j + 2, by omega⟩ from
        Fin.ext (by dsimp [cNx]; exact Nat.mod_eq_of_lt hj)] at this
    refine Set.mem_iUnion.mpr ⟨⟨j, by omega⟩, ?_⟩
    rw [mt_pos (hcr ⟨j, by omega⟩)]
    exact ⟨hmid, by rw [cs01]; linarith, hge⟩
private lemma ccw_int_eq {n : ℕ} (hn : 3 ≤ n) {v : Fin n → Plane} (hv : iCW v) :
    interior (convexHull ℝ (Set.range v)) =
      {p : Plane | ∀ i : Fin n, 0 < cross (v i) (v (cNx i)) p} := by
  let U : Set Plane := {p | ∀ i : Fin n, 0 < cross (v i) (v (cNx i)) p}
  have hU_open : IsOpen U := by
    rw [show U = ⋂ i : Fin n, {p | 0 < cross (v i) (v (cNx i)) p} by
      ext p; simp [U]]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (ct_cr _ _)
  have hU_sub : U ⊆ convexHull ℝ (Set.range v) := fun p hp =>
    (cw_mm hn hv p).mpr fun i => (hp i).le
  refine Set.Subset.antisymm (fun p hp i => ?_) (interior_maximal hU_sub hU_open)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  let a := v i; let b := v (cNx i)
  have hab : 0 < dist a b := dist_pos.mpr fun e => cN_ne (by omega) i (cw_ij hn hv e.symm)
  let δ := ε / (2 * dist a b); let q : Plane := p + δ • pt (py b - py a) (-(px b - px a))
  have h1 : (px b - px a) ^ 2 + (py b - py a) ^ 2 = dist a b ^ 2 := by rw [dsq_eq]; ring
  have hdist : dist q p = ε / 2 := by
    have hsq : dist q p ^ 2 = (ε / 2) ^ 2 := by
      rw [dsq_eq]; simp only [q, px_add, py_add, px_smul, py_smul, px_pt, py_pt]
      have := hab.ne'
      calc (p.ofLp 0 + δ * (py b - py a) - px p) ^ 2 +
            (p.ofLp 1 + δ * -(px b - px a) - py p) ^ 2
          = δ ^ 2 * ((px b - px a) ^ 2 + (py b - py a) ^ 2) := by unfold px py; ring
        _ = δ ^ 2 * dist a b ^ 2 := by rw [h1]
        _ = (ε / 2) ^ 2 := by simp only [δ]; field_simp
    nlinarith [dist_nonneg (x := q) (y := p)]
  have hqP : q ∈ convexHull ℝ (Set.range v) :=
    interior_subset (hball (by rw [Metric.mem_ball, hdist]; linarith))
  have hq_ge : 0 ≤ cross a b q := (cw_mm hn hv q).mp hqP i
  have hcr : cross a b q = cross a b p - (ε / 2) * dist a b := by
    have := hab.ne'
    calc cross a b q
        = cross a b p - δ * ((px b - px a) ^ 2 + (py b - py a) ^ 2) := by
          simp only [q, cross, px_add, py_add, px_smul, py_smul, px_pt, py_pt]; ring
      _ = cross a b p - δ * dist a b ^ 2 := by rw [h1]
      _ = cross a b p - (ε / 2) * dist a b := by simp only [δ]; field_simp
  linarith [mul_pos (half_pos hε) hab]
private lemma ccw_ee {n : ℕ} (hn : 3 ≤ n) {v : Fin n → Plane} (hv : iCW v)
    (i : Fin n) {p : Plane} (hp : p ∈ convexHull ℝ (Set.range v)) :
    cross (v i) (v (cNx i)) p = 0 ↔
      p ∈ segment ℝ (v i) (v (cNx i)) := by
  let a := v i; let b := v (cNx i)
  constructor
  · intro h0
    have hconv : p ∈ convexHull ℝ ((Finset.univ.image v : Finset Plane) : Set Plane) := by
      simpa using hp
    rw [Finset.convexHull_eq] at hconv
    obtain ⟨w, hw0, hw1, hcm⟩ := hconv; rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
    have hlin : ∀ S : Finset Plane,
        cross a b (∑ z ∈ S, w z • z) =
        ∑ z ∈ S, w z * cross a b z + (1 - ∑ z ∈ S, w z) * cross a b 0 := by
      intro S; refine Finset.induction_on S (by simp) fun x T hx ih => ?_
      rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx]
      have : ∀ u q : Plane, ∀ t : ℝ,
          cross a b (t • u + q) = t * cross a b u + cross a b q - t * cross a b 0 := fun u q t => by
        unfold cross; simp only [px_add, py_add, px_smul, py_smul, px_zero, py_zero]; ring
      rw [this, ih]; ring
    have hsum0 : ∑ z ∈ Finset.univ.image v, w z * cross a b z = 0 := by
      have h1 := hlin (Finset.univ.image v)
      have hcm' : ∑ z ∈ Finset.univ.image v, w z • z = p := hcm
      rw [hcm', hw1, sub_self, zero_mul, add_zero, h0] at h1; exact h1.symm
    have hterm_nn : ∀ z ∈ Finset.univ.image v, 0 ≤ w z * cross a b z := fun z hz => by
      refine mul_nonneg (hw0 z hz) ?_
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
      by_cases hki : k = i
      · subst hki; unfold cross; linarith
      · by_cases hkn : k = cNx i
        · subst hkn; unfold cross; linarith
        · exact (cw_ep hn hv i k hki hkn).le
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0
    have hvan : ∀ z ∈ Finset.univ.image v, z ≠ a → z ≠ b → w z = 0 := fun z hz hza hzb => by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
      exact (mul_eq_zero.mp (hall0 _ hz)).resolve_right
        (cw_ep hn hv i k (fun e => hza (congrArg v e))
          (fun e => hzb (congrArg v e))).ne'
    have hab : a ≠ b := fun e => cN_ne (by omega) i (cw_ij hn hv e.symm)
    have haM : a ∈ Finset.univ.image v := Finset.mem_image_of_mem v (Finset.mem_univ i)
    have hbM : b ∈ Finset.univ.image v := Finset.mem_image_of_mem v (Finset.mem_univ _)
    have hsub : ({a, b} : Finset Plane) ⊆ Finset.univ.image v := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact haM
      · rw [Finset.mem_singleton.mp hz']; exact hbM
    have hw_ab : w a + w b = 1 := by
      rw [← Finset.sum_pair hab, ← hw1]
      exact Finset.sum_subset hsub fun z hz hnot =>
        hvan z hz (fun e => hnot (by simp [e])) (fun e => hnot (by simp [e]))
    have hp_ab : w a • a + w b • b = p := by
      have hcm' : ∑ z ∈ Finset.univ.image v, w z • z = p := hcm
      rw [← Finset.sum_pair (f := fun z => w z • z) hab, ← hcm']
      exact Finset.sum_subset hsub fun z hz hnot => by
        rw [hvan z hz (fun e => hnot (by simp [e])) (fun e => hnot (by simp [e])), zero_smul]
    exact ⟨w a, w b, hw0 a haM, hw0 b hbM, hw_ab, hp_ab⟩
  · rintro ⟨s, t, _, _, hst, rfl⟩; rw [show t = 1 - s by linarith]
    unfold cross; simp only [px_add, py_add, px_smul, py_smul]; ring
private lemma ccw_rfan {n : ℕ} (hn : 3 ≤ n) {v : Fin n → Plane} (hv : iCW v)
    {O : Plane} (hO : O ∈ interior (convexHull ℝ (Set.range v))) :
    let P := convexHull ℝ (Set.range v)
    let Δ : Fin n → Set Plane := fun i => tri O (v i) (v (cNx i))
    (∀ i, 0 < cross O (v i) (v (cNx i))) ∧
    Pairwise (fun i j => Disjoint (interior (Δ i)) (interior (Δ j))) ∧
    (⋃ i, Δ i) = P := by
  intro P Δ
  have hO_pos : ∀ i : Fin n, 0 < cross (v i) (v (cNx i)) O := by
    have hO' : O ∈ interior (convexHull ℝ (Set.range v)) := hO
    rw [ccw_int_eq hn hv] at hO'; exact hO'
  have hcr : ∀ i : Fin n, 0 < cross O (v i) (v (cNx i)) := fun i => by
    rw [← cr_cyc]; exact hO_pos i
  have hbdd : Bornology.IsBounded P := by
    rw [show P = convexHull ℝ ((Finset.univ.image v : Finset Plane) : Set Plane) by simp [P]]
    exact bd_hl _
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall O
  have hlin : ∀ k : Fin n, ∀ p : Plane, ∀ t : ℝ,
      cross (v k) (v (cNx k)) (O + t • (p - O)) =
      cross (v k) (v (cNx k)) O +
        t * (cross (v k) (v (cNx k)) p -
          cross (v k) (v (cNx k)) O) := fun k p t => by
    have := cr_aff (v k) (v (cNx k)) O p t
    rw [show (1 - t) • O + t • p = O + t • (p - O) by module] at this; linarith
  refine ⟨hcr, ?_, ?_⟩
  · intro i j hij
    refine Set.disjoint_left.mpr fun p hpi hpj => ?_
    rw [it_pos (hcr i)] at hpi; rw [it_pos (hcr j)] at hpj
    rcases hpi with ⟨_, ci3, ci1⟩; rcases hpj with ⟨_, cj3, cj1⟩
    let b (k : Fin n) := cross (v k) (v (cNx k)) p -
      cross (v k) (v (cNx k)) O
    let t (k : Fin n) := cross (v k) (v (cNx k)) O / (-b k)
    have hb_eq : ∀ k : Fin n, -b k = cross O (v k) p + cross (v (cNx k)) O p :=
      fun k => by dsimp [b]; unfold cross; ring
    have hbi : 0 < -b i := by rw [hb_eq]; linarith
    have hbj : 0 < -b j := by rw [hb_eq]; linarith
    have hhit : ∀ k : Fin n, 0 < cross O (v k) p → 0 < cross (v (cNx k)) O p →
        ∃ s u : ℝ, 0 < s ∧ 0 < u ∧ s + u = 1 ∧
          s • v k + u • v (cNx k) = O + t k • (p - O) := by
      intro k hk1 hk3
      have hbk : 0 < -b k := by rw [hb_eq]; linarith
      refine ⟨cross (v (cNx k)) O p / (-b k), cross O (v k) p / (-b k),
        div_pos hk3 hbk, div_pos hk1 hbk, by rw [← add_div, div_eq_one_iff_eq hbk.ne', hb_eq,
          add_comm], ?_⟩
      have hbary := (bary_id (hcr k).ne' p).2; have hne := hbk.ne'; have hck := (hcr k).ne'
      have hcc : cross (v k) (v (cNx k)) O =
          cross O (v k) (v (cNx k)) := cr_cyc ..
      apply pt_ext
      · have hx := congrArg px hbary
        simp only [px_add, px_smul, px_sub, t, hcc] at hx ⊢
        have hsum : cross (v k) (v (cNx k)) p +
            cross (v (cNx k)) O p + cross O (v k) p =
            cross O (v k) (v (cNx k)) := by unfold cross; ring
        have hbk_def : -b k = cross O (v k) (v (cNx k)) -
            cross (v k) (v (cNx k)) p := by linarith [hb_eq k]
        have hx' : px p * cross O (v k) (v (cNx k)) =
            cross (v k) (v (cNx k)) p * px O +
            cross (v (cNx k)) O p * px (v k) +
            cross O (v k) p * px (v (cNx k)) := by
          rw [hx]; simp only [add_mul, mul_right_comm _ _ (cross O (v k) (v (cNx k))),
            div_mul_cancel₀ _ hck]
        have hgoal : (cross (v (cNx k)) O p * px (v k) +
            cross O (v k) p * px (v (cNx k))) =
            px O * (-b k) + cross O (v k) (v (cNx k)) * (px p - px O) := by
          linear_combination -hx' - px O * hbk_def
        calc cross (v (cNx k)) O p / -b k * px (v k) +
              cross O (v k) p / -b k * px (v (cNx k))
            = (cross (v (cNx k)) O p * px (v k) +
                cross O (v k) p * px (v (cNx k))) / (-b k) := by ring
          _ = (px O * (-b k) + cross O (v k) (v (cNx k)) * (px p - px O)) /
                (-b k) := by rw [hgoal]
          _ = px O + cross O (v k) (v (cNx k)) / -b k * (px p - px O) := by
                rw [add_div, mul_div_cancel_right₀ _ hne, mul_div_right_comm]
      · have hy := congrArg py hbary
        simp only [py_add, py_smul, py_sub, t, hcc] at hy ⊢
        have hsum : cross (v k) (v (cNx k)) p +
            cross (v (cNx k)) O p + cross O (v k) p =
            cross O (v k) (v (cNx k)) := by unfold cross; ring
        have hbk_def : -b k = cross O (v k) (v (cNx k)) -
            cross (v k) (v (cNx k)) p := by linarith [hb_eq k]
        have hy' : py p * cross O (v k) (v (cNx k)) =
            cross (v k) (v (cNx k)) p * py O +
            cross (v (cNx k)) O p * py (v k) +
            cross O (v k) p * py (v (cNx k)) := by
          rw [hy]; simp only [add_mul, mul_right_comm _ _ (cross O (v k) (v (cNx k))),
            div_mul_cancel₀ _ hck]
        have hgoal : (cross (v (cNx k)) O p * py (v k) +
            cross O (v k) p * py (v (cNx k))) =
            py O * (-b k) + cross O (v k) (v (cNx k)) * (py p - py O) := by
          linear_combination -hy' - py O * hbk_def
        calc cross (v (cNx k)) O p / -b k * py (v k) +
              cross O (v k) p / -b k * py (v (cNx k))
            = (cross (v (cNx k)) O p * py (v k) +
                cross O (v k) p * py (v (cNx k))) / (-b k) := by ring
          _ = (py O * (-b k) + cross O (v k) (v (cNx k)) * (py p - py O)) /
                (-b k) := by rw [hgoal]
          _ = py O + cross O (v k) (v (cNx k)) / -b k * (py p - py O) := by
                rw [add_div, mul_div_cancel_right₀ _ hne, mul_div_right_comm]
    obtain ⟨si, ui, hsi, hui, hsiu, heqi⟩ := hhit i ci1 ci3
    obtain ⟨sj, uj, hsj, huj, hsju, heqj⟩ := hhit j cj1 cj3
    have hqi_seg : O + t i • (p - O) ∈ segment ℝ (v i) (v (cNx i)) :=
      ⟨si, ui, hsi.le, hui.le, hsiu, heqi⟩
    have hseg_sub : ∀ k : Fin n, segment ℝ (v k) (v (cNx k)) ⊆ P := fun k => by
      rw [← convexHull_pair]
      exact convexHull_mono fun z hz => by
        rcases Set.mem_insert_iff.mp hz with rfl | h
        · exact ⟨k, rfl⟩
        · rw [Set.mem_singleton_iff.mp h]; exact ⟨_, rfl⟩
    have hqiP : O + t i • (p - O) ∈ P := hseg_sub i hqi_seg
    have hqjP : O + t j • (p - O) ∈ P := hseg_sub j ⟨sj, uj, hsj.le, huj.le, hsju, heqj⟩
    have hti_eq : t i = t j := by
      have h1 := (cw_mm hn hv _).mp hqjP i; have h2 := (cw_mm hn hv _).mp hqiP j
      rw [hlin] at h1 h2
      have h1' : t j * (-b i) ≤ cross (v i) (v (cNx i)) O :=
        sub_nonneg.mp (by dsimp only [b]; linarith)
      have h2' : t i * (-b j) ≤ cross (v j) (v (cNx j)) O :=
        sub_nonneg.mp (by dsimp only [b]; linarith)
      exact le_antisymm ((le_div_iff₀ hbj).mpr h2') ((le_div_iff₀ hbi).mpr h1')
    rw [← hti_eq] at heqj
    have hcr0 : cross (v i) (v (cNx i))
        (sj • v j + uj • v (cNx j)) = 0 := by
      rw [heqj]; exact (ccw_ee hn hv i hqiP).mpr hqi_seg
    have hexp : cross (v i) (v (cNx i))
        (sj • v j + uj • v (cNx j)) =
        sj * cross (v i) (v (cNx i)) (v j) +
        uj * cross (v i) (v (cNx i)) (v (cNx j)) := by
      rw [show uj = 1 - sj by linarith]
      unfold cross; simp only [px_add, py_add, px_smul, py_smul]; ring
    rw [hexp] at hcr0
    have hge1 := (cw_mm hn hv (v j)).mp (subset_convexHull ℝ _ ⟨j, rfl⟩) i
    have hge2 := (cw_mm hn hv (v (cNx j))).mp
      (subset_convexHull ℝ _ ⟨cNx j, rfl⟩) i
    have hji : j = cNx i := by
      by_contra hne; linarith [mul_pos hsj (cw_ep hn hv i j hij.symm hne), mul_nonneg huj.le hge2]
    have hni : cNx j = i := by
      by_contra hne; linarith [mul_nonneg hsj.le hge1,
        mul_pos huj (cw_ep hn hv i (cNx j) hne
          (by rw [← hji]; exact cN_ne (by omega) j))]
    have h1 : (i.1 + 1) % n = j.1 := (congrArg Fin.val hji).symm
    have h2 : (j.1 + 1) % n = i.1 := congrArg Fin.val hni
    have h3 : (i.1 + 2) % n = i.1 := by
      rw [show i.1 + 2 = (i.1 + 1) + 1 by omega, ← Nat.mod_add_mod, h1, h2]
    by_cases hc : i.1 + 2 < n
    · rw [Nat.mod_eq_of_lt hc] at h3; omega
    · rw [← Nat.add_sub_cancel' (show n ≤ i.1 + 2 by omega), Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)] at h3
      omega
  · refine Set.Subset.antisymm (Set.iUnion_subset fun i =>
      convexHull_min (by
        intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact interior_subset hO
        · exact subset_convexHull ℝ _ ⟨i, rfl⟩
        · exact subset_convexHull ℝ _ ⟨_, rfl⟩) (convex_convexHull ℝ _)) ?_
    intro p hp
    by_cases hpO : p = O
    · subst hpO; exact Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, ct0⟩
    · let a (i : Fin n) := cross (v i) (v (cNx i)) O
      let b (i : Fin n) := cross (v i) (v (cNx i)) p - a i
      have hex_neg : ∃ i : Fin n, b i < 0 := by
        by_contra hall
        have hge : ∀ i, 0 ≤ b i := fun i => not_lt.mp fun h => hall ⟨i, h⟩
        have hdp : 0 < ‖p - O‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpO)
        let t : ℝ := (max R 0 + 1) / ‖p - O‖
        have ht : 0 < t := by positivity
        have hqP : O + t • (p - O) ∈ P := (cw_mm hn hv _).mpr fun i => by
          rw [hlin]; exact add_nonneg (hO_pos i).le (mul_nonneg ht.le (hge i))
        have hleR := Metric.mem_closedBall.mp (hR hqP)
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
          div_mul_cancel₀ _ hdp.ne'] at hleR
        linarith [le_max_left R 0]
      let S : Finset (Fin n) := Finset.univ.filter fun i => b i < 0
      obtain ⟨i₀, hi₀⟩ := hex_neg
      obtain ⟨im, himS, hmin⟩ := S.exists_min_image (fun i => a i / (-b i))
        ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
      have hbim : b im < 0 := (Finset.mem_filter.mp himS).2; let tm : ℝ := a im / (-b im)
      have htm1 : 1 ≤ tm := by
        rw [one_le_div (neg_pos.mpr hbim)]; dsimp [a, b]
        linarith [(cw_mm hn hv p).mp hp im]
      have htm_pos : 0 < tm := by linarith
      let q : Plane := O + tm • (p - O)
      have hqP : q ∈ P := (cw_mm hn hv q).mpr fun i => by
        rw [hlin]
        by_cases hbi : b i < 0
        · have hle := (le_div_iff₀ (neg_pos.mpr hbi)).mp
            (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbi⟩))
          change tm * (-b i) ≤ a i at hle; linarith
        · exact add_nonneg (hO_pos i).le (mul_nonneg htm_pos.le (not_lt.mp hbi))
      have hq0 : cross (v im) (v (cNx im)) q = 0 := by
        rw [hlin]; change a im + (a im / -b im) * b im = 0
        have hne : b im ≠ 0 := hbim.ne; field_simp; ring
      obtain ⟨s, u, hs, hu, hsu, hqeq⟩ := (ccw_ee hn hv im hqP).mp hq0
      refine Set.mem_iUnion.mpr ⟨im, (mem_tri ..).mpr
        ⟨1 - 1 / tm, s / tm, u / tm, sub_nonneg.mpr (div_le_one_of_le₀ htm1 htm_pos.le),
          div_nonneg hs htm_pos.le, div_nonneg hu htm_pos.le,
          by have := htm_pos.ne'; field_simp; linarith, ?_⟩⟩
      have hpeq : p = (1 - 1 / tm) • O + (1 / tm) • q := by
        have := htm_pos.ne'; dsimp [q]
        apply pt_ext <;> simp only [px_add, py_add, px_smul, py_smul, px_sub, py_sub] <;>
          field_simp <;> ring
      rw [hpeq, ← hqeq, show s / tm = (1 / tm) * s by ring, show u / tm = (1 / tm) * u by ring]
      module
private lemma fat_bd {n : ℕ} (hn : 3 ≤ n) {v : Fin n → Plane} (hv : iCW v)
    (hdiam : Metric.diam (convexHull ℝ (Set.range v)) = 1)
    (hu0 : pt 0 0 ∈ Set.range v) (hu1 : pt 1 0 ∈ Set.range v)
    {iw : Fin n} (hfat : 1 / (5 * (n : ℝ)) < |py (v iw)|) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 704 * n ^ 3 ∧
      HasEquidiameterTriangulation (convexHull ℝ (Set.range v)) m := by
  let P := convexHull ℝ (Set.range v)
  have hbdd : Bornology.IsBounded P := by
    rw [show P = convexHull ℝ ((Finset.univ.image v : Finset Plane) : Set Plane) by simp [P]]
    exact bd_hl _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega); let H : ℝ := |py (v iw)|
  have hH_pos : 0 < H := lt_trans (by positivity) hfat
  let a : Plane := @ite _ (0 ≤ py (v iw)) (Classical.propDecidable _) (pt 0 0) (pt 1 0)
  let b : Plane := @ite _ (0 ≤ py (v iw)) (Classical.propDecidable _) (pt 1 0) (pt 0 0)
  let c : Plane := v iw
  have habc_cr : cross a b c = H := by
    by_cases h : 0 ≤ py (v iw)
    · simp only [a, b, c, if_pos h, H, abs_of_nonneg h, cross, px_pt, py_pt]; ring
    · simp only [a, b, c, if_neg h, H, abs_of_neg (not_le.mp h), cross, px_pt, py_pt]; ring
  have haP : a ∈ P := by
    by_cases h : 0 ≤ py (v iw)
    · rw [show a = pt 0 0 from if_pos h]; exact subset_convexHull ℝ _ hu0
    · rw [show a = pt 1 0 from if_neg h]; exact subset_convexHull ℝ _ hu1
  have hbP : b ∈ P := by
    by_cases h : 0 ≤ py (v iw)
    · rw [show b = pt 1 0 from if_pos h]; exact subset_convexHull ℝ _ hu1
    · rw [show b = pt 0 0 from if_neg h]; exact subset_convexHull ℝ _ hu0
  have hcP : c ∈ P := subset_convexHull ℝ _ ⟨iw, rfl⟩
  have htri_sub : tri a b c ⊆ P :=
    convexHull_min (by rintro _ (rfl | rfl | rfl) <;> assumption) (convex_convexHull ℝ _)
  let la := dist b c; let lb := dist c a; let lc := dist a b
  have hla_pos : 0 < la := dist_pos.mpr fun e =>
    hH_pos.ne' (by rw [← habc_cr, e]; unfold cross; ring)
  have hlb_pos : 0 < lb := dist_pos.mpr fun e =>
    hH_pos.ne' (by rw [← habc_cr, e]; unfold cross; ring)
  have hlc_pos : 0 < lc := dist_pos.mpr fun e =>
    hH_pos.ne' (by rw [← habc_cr, e]; unfold cross; ring)
  have hla1 : la ≤ 1 := hdiam ▸ Metric.dist_le_diam_of_mem hbdd hbP hcP
  have hlb1 : lb ≤ 1 := hdiam ▸ Metric.dist_le_diam_of_mem hbdd hcP haP
  have hlc1 : lc ≤ 1 := hdiam ▸ Metric.dist_le_diam_of_mem hbdd haP hbP; let S := la + lb + lc
  have hS_pos : 0 < S := by positivity
  have hS3 : S ≤ 3 := by linarith
  let ρ : ℝ := H / S
  have hρ_lo : 1 / (15 * (n : ℝ)) < ρ := calc
    1 / (15 * (n : ℝ)) = (1 / (5 * (n : ℝ))) / 3 := by ring
    _ < H / 3 := by gcongr
    _ ≤ H / S := div_le_div_of_nonneg_left hH_pos.le hS_pos hS3
  have hρ_pos : 0 < ρ := lt_trans (by positivity) hρ_lo
  let O : Plane := (la / S) • a + (lb / S) • b + (lc / S) • c
  have hw_sum : la / S + lb / S + lc / S = 1 := by dsimp [S]; field_simp
  have hball : Metric.ball O ρ ⊆ interior P := by
    refine Set.Subset.trans ?_ (interior_mono htri_sub)
    intro q hq
    have hqlt : dist q O < ρ := Metric.mem_ball.mp hq; rw [it_pos (habc_cr ▸ hH_pos)]
    have h1 : cross a b O = lc * ρ := by
      rw [cr_br a b a b c _ _ _ hw_sum, show cross a b a = 0 by exact cz1 _ _,
        show cross a b b = 0 by exact cz2 _ _, habc_cr]; dsimp [ρ]; ring
    have h2 : cross b c O = la * ρ := by
      rw [cr_br b c a b c _ _ _ hw_sum, show cross b c b = 0 by exact cz1 _ _,
        show cross b c c = 0 by exact cz2 _ _, cr_cyc, habc_cr]; dsimp [ρ]; ring
    have h3 : cross c a O = lb * ρ := by
      rw [cr_br c a a b c _ _ _ hw_sum, show cross c a a = 0 by exact cz2 _ _,
        show cross c a c = 0 by exact cz1 _ _, ← cr_cyc c a b, habc_cr]; dsimp [ρ]; ring
    have d1 := (abs_le.mp (abs_cr a b q O)).1
    have d2 := (abs_le.mp (abs_cr b c q O)).1
    have d3 := (abs_le.mp (abs_cr c a q O)).1
    exact ⟨by linarith [mul_pos hla_pos (sub_pos.mpr hqlt)],
      by linarith [mul_pos hlb_pos (sub_pos.mpr hqlt)],
      by linarith [mul_pos hlc_pos (sub_pos.mpr hqlt)]⟩
  have hO_int : O ∈ interior P := hball (Metric.mem_ball_self hρ_pos)
  obtain ⟨hfan_cr, hfan_pw, hfan_u⟩ := ccw_rfan hn hv hO_int
  have hvi_ge : ∀ i : Fin n, ρ ≤ dist O (v i) := fun i => by
    by_contra hlt
    have hmem : v i ∈ interior P := hball (by rw [Metric.mem_ball, dist_comm]; exact not_le.mp hlt)
    have hpos := (ccw_int_eq hn hv ▸ hmem) i
    have hz : cross (v i) (v (cNx i)) (v i) = 0 := by unfold cross; ring
    linarith
  have hcut : ∀ i : Fin n,
      ∃ L : List (Plane × Plane × Plane),
        1 ≤ L.length ∧ L.length ≤ 704 * n ^ 2 ∧
        TriCut (tri O (v i) (v (cNx i))) ρ L := fun i => by
    let Ti := tri O (v i) (v (cNx i))
    have hTi_sub : Ti ⊆ P := convexHull_min (by
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact interior_subset hO_int
      · exact subset_convexHull ℝ _ ⟨i, rfl⟩
      · exact subset_convexHull ℝ _ ⟨_, rfl⟩) (convex_convexHull ℝ _)
    have hdi_lo : ρ ≤ Metric.diam Ti :=
      le_trans (hvi_ge i) (by dsimp [Ti]; rw [dm_tr]; exact le_max_left _ _)
    have hdi_hi : Metric.diam Ti ≤ 1 := hdiam ▸ Metric.diam_mono hTi_sub hbdd
    obtain ⟨L, hL1, hL2, hL⟩ := ct_any (hfan_cr i).ne' hρ_pos hdi_lo
    have hceil : Nat.ceil (Metric.diam Ti / (2 * ρ)) ≤ 8 * n := by
      refine Nat.ceil_le.mpr ?_
      rw [Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (mul_pos two_pos hρ_pos)]
      have : 1 < ρ * (15 * (n : ℝ)) := (div_lt_iff₀ (by positivity)).mp hρ_lo; linarith
    have hsq_le : Nat.ceil (Metric.diam Ti / (2 * ρ)) ^ 2 ≤ 64 * n ^ 2 := by
      calc Nat.ceil (Metric.diam Ti / (2 * ρ)) ^ 2
          ≤ (8 * n) ^ 2 := Nat.pow_le_pow_left hceil 2
        _ = 64 * n ^ 2 := by ring
    exact ⟨L, hL1, le_trans hL2 (by linarith), hL⟩
  choose L hL1 hL2 hL using hcut
  have hall := (TriCut.biUnion_fin hρ_pos hL hfan_pw).cg_s hfan_u
  let M := (List.finRange n).flatMap L
  have hM_hi : M.length ≤ 704 * n ^ 3 := by
    have hsum : ∀ l : List (Fin n), (l.flatMap L).length ≤ l.length * (704 * n ^ 2) := by
      intro l; induction l with
      | nil => simp
      | cons i tl ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        rw [Nat.add_mul, Nat.one_mul]; linarith [hL2 i]
    calc M.length ≤ (List.finRange n).length * (704 * n ^ 2) := hsum _
      _ = n * (704 * n ^ 2) := by rw [List.length_finRange]
      _ = 704 * n ^ 3 := by ring
  have hM_lo : 1 ≤ M.length := by
    let i0 : Fin n := ⟨0, by omega⟩
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil (L i0) (List.ne_nil_of_length_pos (hL1 i0))
    exact List.length_pos_of_mem (List.mem_flatMap.mpr ⟨i0, List.mem_finRange i0, ht⟩)
  exact ⟨M.length, hM_lo, hM_hi, od_has hall.toHasOfDiam⟩

/-! ### Module 4: Two-sided flat-base zipper and thin-regime linear `64 * n` upper bound -/
private noncomputable def refX : Plane ≃ᵃ[ℝ] Plane :=
  let lin : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p => pt (-px p) (py p)
      map_add' := fun p q => by apply pt_ext <;> simp [px_pt, py_pt, px_add, py_add]; ring
      map_smul' := fun t p => by apply pt_ext <;> simp [px_pt, py_pt, px_smul, py_smul] }
  let linEq : Plane ≃ₗ[ℝ] Plane :=
    { lin with
      invFun := lin
      left_inv := fun p => by apply pt_ext <;> simp [lin, px_pt, py_pt]
      right_inv := fun p => by apply pt_ext <;> simp [lin, px_pt, py_pt] }
  { toFun := fun p => pt (1 - px p) (py p)
    invFun := fun p => pt (1 - px p) (py p)
    left_inv := fun p => by apply pt_ext <;> simp [px_pt, py_pt]
    right_inv := fun p => by apply pt_ext <;> simp [px_pt, py_pt]
    linear := linEq
    map_vadd' := fun p v => by
      change pt (1 - px (v + p)) (py (v + p)) = linEq v + pt (1 - px p) (py p)
      apply pt_ext <;> simp [linEq, lin, px_pt, py_pt, px_add, py_add]; ring }
private lemma dist_refX (p q : Plane) : dist (refX p) (refX q) = dist p q := by
  have : dist (refX p) (refX q) ^ 2 = dist p q ^ 2 := by
    rw [dsq_eq, dsq_eq]; change (1 - px p - (1 - px q)) ^ 2 + (py p - py q) ^ 2 = _; ring
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp this
private lemma cr_refX (a b c : Plane) : cross (refX a) (refX b) (refX c) = -cross a b c := by
  change (1 - px b - (1 - px a)) * (py c - py a) - (py b - py a) * (1 - px c - (1 - px a)) = _
  unfold cross; ring
private noncomputable def refY : Plane ≃ᵃ[ℝ] Plane :=
  let lin : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p => pt (px p) (-py p)
      map_add' := fun p q => by apply pt_ext <;> simp [px_pt, py_pt, px_add, py_add]; ring
      map_smul' := fun t p => by apply pt_ext <;> simp [px_pt, py_pt, px_smul, py_smul] }
  let linEq : Plane ≃ₗ[ℝ] Plane :=
    { lin with
      invFun := lin
      left_inv := fun p => by apply pt_ext <;> simp [lin, px_pt, py_pt]
      right_inv := fun p => by apply pt_ext <;> simp [lin, px_pt, py_pt] }
  { toFun := fun p => pt (px p) (-py p)
    invFun := fun p => pt (px p) (-py p)
    left_inv := fun p => by apply pt_ext <;> simp [px_pt, py_pt]
    right_inv := fun p => by apply pt_ext <;> simp [px_pt, py_pt]
    linear := linEq
    map_vadd' := fun p v => by
      change pt (px (v + p)) (-py (v + p)) = linEq v + pt (px p) (-py p)
      apply pt_ext <;> simp [linEq, lin, px_pt, py_pt, px_add, py_add]; ring }
private lemma dist_refY (p q : Plane) : dist (refY p) (refY q) = dist p q := by
  have : dist (refY p) (refY q) ^ 2 = dist p q ^ 2 := by
    rw [dsq_eq, dsq_eq]; change (px p - px q) ^ 2 + (-py p - -py q) ^ 2 = _; ring
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp this
private lemma cross_refY (a b c : Plane) : cross (refY a) (refY b) (refY c) = -cross a b c := by
  change (px b - px a) * (-py c - -py a) - (-py b - -py a) * (px c - px a) = _; unfold cross; ring
private lemma TriCut.map_isometry (Φ : Plane ≃ᵃ[ℝ] Plane)
    (hdist : ∀ p q, dist (Φ p) (Φ q) = dist p q)
    {P : Set Plane} {r : ℝ} {L : List (Plane × Plane × Plane)}
    (hL : TriCut (Φ '' P) r L) :
    TriCut P r (L.map fun t => (Φ.symm t.1, Φ.symm t.2.1, Φ.symm t.2.2)) := by
  have hsymm_d : ∀ p q, dist (Φ.symm p) (Φ.symm q) = dist p q := fun p q => by
    rw [← hdist (Φ.symm p) (Φ.symm q), Φ.apply_symm_apply, Φ.apply_symm_apply]
  have htri : ∀ a b c, tri (Φ.symm a) (Φ.symm b) (Φ.symm c) = Φ.symm '' tri a b c := fun a b c => by
    unfold tri; rw [← AffineEquiv.coe_toAffineMap, (Φ.symm.toAffineMap).image_convexHull]
    congr 1; ext z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image,
      AffineEquiv.coe_toAffineMap]
    exact ⟨by rintro (rfl | rfl | rfl)
              · exact ⟨a, Or.inl rfl, rfl⟩
              · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
              · exact ⟨c, Or.inr (Or.inr rfl), rfl⟩,
      by rintro ⟨w, rfl | rfl | rfl, rfl⟩ <;> simp⟩
  let hhomeo : Homeomorph Plane Plane :=
    { toEquiv := Φ.symm.toEquiv
      continuous_toFun := (isometry_iff_dist_eq.mpr hsymm_d).continuous
      continuous_invFun := (isometry_iff_dist_eq.mpr hdist).continuous }
  rcases hL with ⟨hr, hnd, hd, hpw, hu⟩
  refine ⟨hr, ?_, ?_, List.pairwise_map.mpr ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    intro hcr; apply hnd s hs
    by_cases hba : Φ.symm s.2.1 = Φ.symm s.1
    · rw [Φ.symm.injective hba]; unfold cross; ring
    · have ht : ∃ c0 : ℝ, Φ.symm s.2.2 - Φ.symm s.1 = c0 • (Φ.symm s.2.1 - Φ.symm s.1) := by
        unfold cross at hcr
        by_cases hx : px (Φ.symm s.2.1) = px (Φ.symm s.1)
        · have hy : py (Φ.symm s.2.1) - py (Φ.symm s.1) ≠ 0 := fun e =>
            hba (pt_ext hx (sub_eq_zero.mp e))
          refine ⟨(py (Φ.symm s.2.2) - py (Φ.symm s.1)) /
            (py (Φ.symm s.2.1) - py (Φ.symm s.1)), pt_ext ?_ ?_⟩
          · simp only [px_sub, px_smul]; field_simp; linarith
          · simp only [py_sub, py_smul]; field_simp
        · have hx' : px (Φ.symm s.2.1) - px (Φ.symm s.1) ≠ 0 := sub_ne_zero.mpr hx
          refine ⟨(px (Φ.symm s.2.2) - px (Φ.symm s.1)) /
            (px (Φ.symm s.2.1) - px (Φ.symm s.1)), pt_ext ?_ ?_⟩
          · simp only [px_sub, px_smul]; field_simp
          · simp only [py_sub, py_smul]; field_simp; linarith
      obtain ⟨c0, hc0⟩ := ht
      have hca : s.2.2 - s.1 = c0 • (s.2.1 - s.1) := by
        have h1 := Φ.toAffineMap.linearMap_vsub (Φ.symm s.2.2) (Φ.symm s.1)
        have h2 := Φ.toAffineMap.linearMap_vsub (Φ.symm s.2.1) (Φ.symm s.1)
        change Φ.linear (Φ.symm s.2.2 - Φ.symm s.1) = Φ (Φ.symm s.2.2) - Φ (Φ.symm s.1) at h1
        change Φ.linear (Φ.symm s.2.1 - Φ.symm s.1) = Φ (Φ.symm s.2.1) - Φ (Φ.symm s.1) at h2
        simp only [Φ.apply_symm_apply] at h1 h2; rw [← h1, hc0, map_smul, h2]
      have ex : px s.2.2 - px s.1 = c0 * (px s.2.1 - px s.1) := congrArg px hca
      have ey : py s.2.2 - py s.1 = c0 * (py s.2.1 - py s.1) := congrArg py hca
      unfold cross; rw [ex, ey]; ring
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    rw [dm_tr, hsymm_d, hsymm_d, hsymm_d, ← dm_tr]; exact hd s hs
  · refine hpw.imp fun {s₁ s₂} hdisj => ?_
    rw [htri, htri]; change Disjoint (interior (hhomeo '' _)) (interior (hhomeo '' _))
    rw [← hhomeo.image_interior, ← hhomeo.image_interior]
    exact Set.disjoint_image_of_injective hhomeo.injective hdisj
  · ext x; simp only [List.mem_map, Set.mem_iUnion]; constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, hx⟩
      rw [htri] at hx; obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨z, hz, rfl⟩ : y ∈ Φ '' P := hu ▸ Set.mem_biUnion hs hy; simpa using hz
    · intro hx
      obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp (show Φ x ∈ ⋃ s ∈ L, tri s.1 s.2.1 s.2.2 from
        hu ▸ ⟨x, hx, rfl⟩)
      exact ⟨_, ⟨s, hs, rfl⟩, htri s.1 s.2.1 s.2.2 ▸ ⟨Φ x, hxs, Φ.symm_apply_apply x⟩⟩
private lemma dj_half (P : Set Plane) {a b : Plane} (hab : a ≠ b) :
    Disjoint (interior {z ∈ P | cross a b z ≤ 0}) (interior {z ∈ P | 0 ≤ cross a b z}) := by
  have hd : 0 < dist a b := dist_pos.mpr hab
  have h1 : (px b - px a) ^ 2 + (py b - py a) ^ 2 = dist a b ^ 2 := by rw [dsq_eq]; ring
  refine Set.disjoint_left.mpr fun z hz1 hz2 => ?_
  have h0 : cross a b z = 0 := le_antisymm (interior_subset hz1).2 (interior_subset hz2).2
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz1; let δ := ε / (2 * dist a b)
  let q := z + δ • pt (-(py b - py a)) (px b - px a)
  have hdist : dist q z < ε := by
    have hsq : dist q z ^ 2 = (ε / 2) ^ 2 := by
      rw [dsq_eq]; simp only [q, px_add, py_add, px_smul, py_smul, px_pt, py_pt]
      have := hd.ne'
      calc (z.ofLp 0 + δ * -(py b - py a) - px z) ^ 2 +
            (z.ofLp 1 + δ * (px b - px a) - py z) ^ 2
          = δ ^ 2 * ((px b - px a) ^ 2 + (py b - py a) ^ 2) := by unfold px py; ring
        _ = δ ^ 2 * dist a b ^ 2 := by rw [h1]
        _ = (ε / 2) ^ 2 := by simp only [δ]; field_simp
    have : dist q z = ε / 2 := (sq_eq_sq₀ dist_nonneg (half_pos hε).le).mp hsq
    linarith
  have hqle : cross a b q ≤ 0 := (interior_subset (hball hdist)).2
  have hqcr : cross a b q = (ε / 2) * dist a b := by
    have := hd.ne'
    calc cross a b q = cross a b z + δ * ((px b - px a) ^ 2 + (py b - py a) ^ 2) := by
          simp only [q, cross, px_add, py_add, px_smul, py_smul, px_pt, py_pt]; ring
      _ = 0 + δ * dist a b ^ 2 := by rw [h0, h1]
      _ = (ε / 2) * dist a b := by simp only [δ]; field_simp; ring
  linarith [mul_pos (half_pos hε) hd]
private lemma zip_half_mono {P : Set Plane} (hP_y : ∀ z ∈ P, 0 ≤ py z)
    {qa qb : Plane} {xa xb : ℝ}
    (hya : 0 < py qa) (hyb : 0 < py qb) (hxq : px qa < px qb) (hxab : xa ≤ xb)
    (hxa : px qa < xa) (hxb : px qb < xb) (hxb1 : xb < 1)
    (hsp : ∀ w ∈ P, cross qa qb w ≤ 0) (hsp1 : cross qa qb (pt 1 0) ≤ 0)
    {w : Plane} (hwP : w ∈ P) : (cross qa (pt xa 0) w ≤ 0 → cross qb (pt xb 0) w ≤ 0) ∧
    (0 ≤ cross qb (pt xb 0) w → 0 ≤ cross qa (pt xa 0) w) := by
  have hyw : 0 ≤ py w := hP_y w hwP
  have e3 : 0 < (xb - px qa) * py qb - (xb - px qb) * py qa := by
    have hneg : 0 ≤ (1 - px qa) * py qb - (1 - px qb) * py qa := by
      unfold cross at hsp1; simp only [px_pt, py_pt] at hsp1; linarith
    have hid : (1 - px qa) * ((xb - px qa) * py qb - (xb - px qb) * py qa) =
        (xb - px qa) * ((1 - px qa) * py qb - (1 - px qb) * py qa) +
        (1 - xb) * (px qb - px qa) * py qa := by ring
    have hmp : 0 < (1 - px qa) * ((xb - px qa) * py qb - (xb - px qb) * py qa) := by
      linarith [mul_nonneg (show 0 ≤ xb - px qa by linarith) hneg,
        mul_pos (mul_pos (show 0 < 1 - xb by linarith) (show 0 < px qb - px qa by linarith)) hya]
    exact pos_of_mul_pos_right hmp (by linarith)
  have hval1 : cross qa (pt xa 0) w = (xa - px qa) * py w + py qa * (px w - xa) := by
    unfold cross; simp only [px_pt, py_pt]; ring
  have hval2 : cross qb (pt xb 0) w = (xb - px qb) * py w + py qb * (px w - xb) := by
    unfold cross; simp only [px_pt, py_pt]; ring
  rw [hval1, hval2]
  have hcore : (xa - px qa) * py w + py qa * (px w - xa) ≤ 0 →
      (xb - px qb) * py w + py qb * (px w - xb) ≤ 0 ∧
      ((xb - px qb) * py w + py qb * (px w - xb) = 0 →
        (xa - px qa) * py w + py qa * (px w - xa) = 0) := by
    intro h1
    by_cases hywa : py w ≤ py qa
    · have hid2 : py qa * ((xb - px qb) * py w + py qb * (px w - xb)) =
          py qb * ((xa - px qa) * py w + py qa * (px w - xa)) -
          ((xb - px qa) * py qb - (xb - px qb) * py qa) * py w +
          py qb * (xb - xa) * (py w - py qa) := by ring
      have ht1 : py qb * ((xa - px qa) * py w + py qa * (px w - xa)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hyb.le h1
      have ht2 : 0 ≤ ((xb - px qa) * py qb - (xb - px qb) * py qa) * py w := mul_nonneg e3.le hyw
      have ht3 : py qb * (xb - xa) * (py w - py qa) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hyb.le (by linarith)) (by linarith)
      refine ⟨nonpos_of_mul_nonpos_right (by rw [hid2]; linarith) hya, fun h0 => ?_⟩
      rw [h0, mul_zero] at hid2
      have : py qb * ((xa - px qa) * py w + py qa * (px w - xa)) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hyb.ne'
    · have hspw := hsp w hwP; unfold cross at hspw
      have hid3 : (px qb - px qa) * ((xb - px qb) * py w + py qb * (px w - xb)) =
          (xb - px qb) * ((px qb - px qa) * (py w - py qa) - (py qb - py qa) * (px w - px qa)) +
          ((xb - px qa) * py qb - (xb - px qb) * py qa) * (px w - px qb) := by ring
      have hxw : px w < px qa := by
        have : 0 < (xa - px qa) * (py w - py qa) := mul_pos (by linarith) (by linarith)
        exact sub_neg.mp (neg_of_mul_neg_right (show py qa * (px w - px qa) < 0 by linarith) hya.le)
      have hlt : (xb - px qb) * py w + py qb * (px w - xb) < 0 := by
        have hrhs : (px qb - px qa) * ((xb - px qb) * py w + py qb * (px w - xb)) < 0 := by
          rw [hid3]
          linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ xb - px qb by linarith)
            (show (px qb - px qa) * (py w - py qa) - (py qb - py qa) * (px w - px qa) ≤
              0 by linarith),
            mul_neg_of_pos_of_neg e3 (show px w - px qb < 0 by linarith)]
        exact neg_of_mul_neg_right hrhs (sub_pos.mpr hxq).le
      exact ⟨hlt.le, fun h0 => False.elim (hlt.ne h0)⟩
  refine ⟨fun h1 => (hcore h1).1, fun h2 => ?_⟩
  by_contra hneg
  have h1 : (xa - px qa) * py w + py qa * (px w - xa) < 0 := not_le.mp hneg
  exact h1.ne ((hcore h1.le).2 (le_antisymm (hcore h1.le).1 h2))
private lemma h_sq {r y : ℝ} (hr : 0 < r) (hy0 : 0 ≤ y) (hy1 : y ≤ r / 2) :
    r / 2 < Real.sqrt (r ^ 2 - y ^ 2) :=
  (Real.lt_sqrt (by positivity)).mpr (by nlinarith)
private lemma zip_slope {r : ℝ} (hr : 0 < r) {p0 p1 : Plane}
    (hy0a : 0 ≤ py p0) (hy0b : py p0 ≤ r / 2) (hy1a : 0 ≤ py p1) (hy1b : py p1 ≤ r / 2)
    (hdx : 0 ≤ px p1 - px p0) (hdy : |py p1 - py p0| ≤ (1 / 5) * (px p1 - px p0)) :
    px p0 + Real.sqrt (r ^ 2 - py p0 ^ 2) ≤ px p1 + Real.sqrt (r ^ 2 - py p1 ^ 2) := by
  have h1 : ∀ (sq0 sq1 : ℝ), r / 2 < sq0 → r / 2 < sq1 →
      sq0 ^ 2 = r ^ 2 - py p0 ^ 2 → sq1 ^ 2 = r ^ 2 - py p1 ^ 2 →
      px p0 + sq0 ≤ px p1 + sq1 := by
    intro sq0 sq1 hs0 hs1 e0 e1
    have hprod : (sq0 - sq1) * (sq0 + sq1) = (py p1 - py p0) * (py p1 + py p0) := by linarith
    have hdy2 : py p1 - py p0 ≤ (1 / 5) * (px p1 - px p0) := (abs_le.mp hdy).2
    have hle : (sq0 - sq1) * (sq0 + sq1) ≤ (px p1 - px p0) * (sq0 + sq1) := by
      by_cases hs : py p1 - py p0 ≤ 0
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg hs (show 0 ≤ py p1 + py p0 by linarith)]
      · nlinarith
    have : sq0 - sq1 ≤ px p1 - px p0 := le_of_mul_le_mul_right hle (by linarith); linarith
  exact h1 _ _ (h_sq hr hy0a hy0b) (h_sq hr hy1a hy1b)
    (Real.sq_sqrt (by nlinarith)) (Real.sq_sqrt (by nlinarith))
private lemma zip_step {P : Set Plane} {r : ℝ} (hr : 0 < r)
    (hP_conv : Convex ℝ P) (hP_y : ∀ z ∈ P, 0 ≤ py z)
    (hbase_mem : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → pt x 0 ∈ P) {p q : Plane} {xb xM : ℝ}
    (hpP : p ∈ P) (hqP : q ∈ P)
    (hP_supp : ∀ z ∈ P, cross p q z ≤ 0) (hsupp1 : cross p q (pt 1 0) ≤ 0)
    (hxp : 0 ≤ px p) (hpq_x : px p < px q) (hd : dist p q ≤ r / 2)
    (hyp0 : 0 ≤ py p) (hyp1 : py p ≤ r / 2) (hyq0 : 0 < py q) (hyq1 : py q ≤ r / 2)
    (hxb_lo : px p + Real.sqrt (r ^ 2 - py p ^ 2) ≤ xb)
    (hxb_hi : xb ≤ px p + r) (hxb_M : xb ≤ xM) (hxM1 : xM < 1)
    (hxbq_M : px q + Real.sqrt (r ^ 2 - py q ^ 2) ≤ xM) :
    let xb' := max xb (px q + Real.sqrt (r ^ 2 - py q ^ 2))
    px q + Real.sqrt (r ^ 2 - py q ^ 2) ≤ xb' ∧
    xb' ≤ px q + r ∧ xb' ≤ xM ∧
    ∃ L : List (Plane × Plane × Plane),
      1 ≤ L.length ∧ L.length ≤ 4 ∧
      TriCut {z ∈ P | 0 ≤ cross p (pt xb 0) z ∧ cross q (pt xb' 0) z ≤ 0} r L := by
  intro xb'
  set xbq := px q + Real.sqrt (r ^ 2 - py q ^ 2)
  have hrp_nn : 0 ≤ r ^ 2 - py p ^ 2 := sub_nonneg.mpr ((sq_le_sq₀ hyp0 hr.le).mpr (by linarith))
  have hrq_nn : 0 ≤ r ^ 2 - py q ^ 2 := sub_nonneg.mpr ((sq_le_sq₀ hyq0.le hr.le).mpr (by linarith))
  have hsqp_gt : r / 2 < Real.sqrt (r ^ 2 - py p ^ 2) := h_sq hr hyp0 hyp1
  have hsqq_le : Real.sqrt (r ^ 2 - py q ^ 2) ≤ r :=
    Real.sqrt_le_iff.mpr ⟨hr.le, sub_le_self _ (sq_nonneg _)⟩
  have hxb_gt_q : px q < xb := by
    have := (abs_le.mp (apx q p)).2; rw [dist_comm] at this; linarith
  have hxb'1 : xbq ≤ xb' := le_max_right _ _
  have hxb'2 : xb' ≤ px q + r := max_le (by linarith) (by linarith)
  have hxb'3 : xb' ≤ xM := max_le hxb_M hxbq_M
  refine ⟨hxb'1, hxb'2, hxb'3, ?_⟩
  let B := pt xb 0; let B' := pt xb' 0
  have hBP : B ∈ P := hbase_mem xb (by linarith) (by linarith)
  have hB'P : B' ∈ P := hbase_mem xb' (by linarith [le_max_left xb xbq]) (by linarith)
  have hcr_gen : ∀ x : ℝ, px p < x → x < 1 → 0 < cross (pt x 0) q p := fun x hx1 hx2 => by
    have hneg : 0 ≤ (1 - px p) * py q - (1 - px q) * py p := by
      unfold cross at hsupp1; simp only [px_pt, py_pt] at hsupp1; linarith
    have hid : (1 - px p) * cross (pt x 0) q p =
        (x - px p) * ((1 - px p) * py q - (1 - px q) * py p) +
        (1 - x) * (px q - px p) * py p := by
      simp only [cross, px_pt, py_pt]; ring
    by_cases hyp_z : py p = 0
    · rw [hyp_z] at hid
      have hmp : 0 < (1 - px p) * cross (pt x 0) q p := by
        linarith [mul_pos (show 0 < x - px p by linarith)
          (mul_pos (show 0 < 1 - px p by linarith) hyq0)]
      exact pos_of_mul_pos_right hmp (by linarith)
    · have hyp_p : 0 < py p := lt_of_le_of_ne hyp0 (Ne.symm hyp_z)
      have hmp : 0 < (1 - px p) * cross (pt x 0) q p := by
        linarith [mul_nonneg (show 0 ≤ x - px p by linarith) hneg,
          mul_pos (mul_pos (show 0 < 1 - x by linarith) (show 0 < px q - px p by linarith)) hyp_p]
      exact pos_of_mul_pos_right hmp (by linarith)
  have hcr_Bqp : 0 < cross B q p := hcr_gen xb (by linarith) (by linarith)
  have hBp_lo : r ≤ dist B p := by
    have hsq : r ^ 2 ≤ dist B p ^ 2 := by
      have h1 : r ^ 2 - py p ^ 2 ≤ (xb - px p) ^ 2 :=
        (Real.sq_sqrt hrp_nn).symm.trans_le
          (sq_le_sq' (by linarith [Real.sqrt_nonneg (r ^ 2 - py p ^ 2)]) (by linarith))
      have h2 : dist B p ^ 2 = (xb - px p) ^ 2 + py p ^ 2 := by
        rw [dsq_eq]; simp only [B, px_pt, py_pt]; ring
      linarith
    exact (sq_le_sq₀ hr.le dist_nonneg).mp hsq
  have hBp_sq_hi : dist B p ^ 2 ≤ (5 / 4) * r ^ 2 := by
    rw [dsq_eq]; simp only [B, px_pt, py_pt]
    linarith [(sq_le_sq₀ (by linarith) hr.le).mpr (show xb - px p ≤ r by linarith),
      (sq_le_sq₀ hyp0 (by linarith)).mpr hyp1]
  by_cases hadv : xb < xbq
  · have hxb'_eq : xb' = xbq := max_eq_right hadv.le
    have hBq_lt : dist B q < r := by
      refine lt_of_not_ge fun hge => ?_
      have h1 : (xb - px q) ^ 2 < r ^ 2 - py q ^ 2 :=
        (sq_lt_sq' (by linarith) (by linarith)).trans_eq (Real.sq_sqrt hrq_nn)
      have h2 : dist B q ^ 2 = (xb - px q) ^ 2 + py q ^ 2 := by
        rw [dsq_eq]; simp only [B, px_pt, py_pt]; ring
      have h3 : r ^ 2 ≤ dist B q ^ 2 := sq_le_sq' (by linarith) hge; linarith
    have hBp_lt2 : dist B p < 2 * r := by
      refine lt_of_not_ge fun hge => ?_
      have : (2 * r) ^ 2 ≤ dist B p ^ 2 := sq_le_sq' (by linarith) hge
      linarith [pow_pos hr 2]
    obtain ⟨Lu, hLu1, hLu2, hLu⟩ := cut_c1
      (show cross B p q ≠ 0 by rw [cs12]; exact neg_ne_zero.mpr hcr_Bqp.ne')
      hr hBp_lo hBp_lt2 hBq_lt.le (by linarith)
    have hcr_base : 0 < cross B B' q := by
      have heq : cross B B' q = (xb' - xb) * py q := by
        simp only [B, B', cross, px_pt, py_pt]; ring
      rw [heq]; exact mul_pos (by linarith) hyq0
    have hd_B'q : dist B' q = r := by
      have hsq : dist B' q ^ 2 = r ^ 2 := by
        rw [dsq_eq]; simp only [B', px_pt, py_pt]
        rw [show xb' - px q = Real.sqrt (r ^ 2 - py q ^ 2) by linarith,
          show 0 - py q = -py q by ring, neg_sq, Real.sq_sqrt hrq_nn]; ring
      exact (sq_eq_sq₀ dist_nonneg hr.le).mp hsq
    have hd_BB' : dist B B' ≤ r := by
      have hpxd := (abs_le.mp (apx q p)).2; rw [dist_comm] at hpxd
      have hdiff : xb' - xb ≤ r := by linarith
      have hsq : dist B B' ^ 2 = (xb' - xb) ^ 2 := by
        rw [dsq_eq]; simp only [B, B', px_pt, py_pt]; ring
      rw [(sq_eq_sq₀ dist_nonneg (by linarith)).mp hsq]; exact hdiff
    have hd_base : Metric.diam (tri B B' q) = r := by
      rw [dm_tr, hd_B'q, dist_comm q B]
      exact le_antisymm (max_le hd_BB' (max_le le_rfl hBq_lt.le))
        (le_trans (le_max_left _ _) (le_max_right _ _))
    have hdisj : Disjoint (interior (tri B p q)) (interior (tri B B' q)) :=
      dj_sp
        (by rw [cs12]; exact neg_ne_zero.mpr hcr_Bqp.ne')
        (u := B) (v := q)
        (fun e => hyq0.ne' (by simpa [B, py_pt] using (congrArg py e).symm))
        (by unfold cross; linarith) hcr_Bqp.le (by unfold cross; linarith)
        (by unfold cross; linarith) (by rw [cs12]; linarith) (by unfold cross; linarith)
    have hunion : tri B p q ∪ tri B B' q =
        {z ∈ P | 0 ≤ cross p B z ∧ cross q B' z ≤ 0} := by
      refine Set.Subset.antisymm ?_ fun z ⟨hzP, hz1, hz2⟩ => ?_
      · rintro z (hz | hz)
        · have hzP : z ∈ P :=
            convexHull_min (by rintro _ (rfl | rfl | rfl) <;> assumption) hP_conv hz
          obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hws, rfl⟩ := (mem_tri B p q z).mp hz
          refine ⟨hzP, ?_, ?_⟩
          · rw [cr_br p B B p q w₀ w₁ w₂ hws, show cross p B B = 0 by exact cz2 _ _,
              show cross p B p = 0 by exact cz1 _ _,
              show cross p B q = cross B q p by unfold cross; ring]
            linarith [mul_nonneg hw₂ hcr_Bqp.le]
          · rw [cr_br q B' B p q w₀ w₁ w₂ hws, show cross q B' q = 0 by exact cz1 _ _,
              show cross q B' B = -cross B B' q by unfold cross; ring,
              show cross q B' p = -cross B' q p by unfold cross; ring]
            have hcr' : 0 < cross B' q p := hcr_gen xb' (by linarith) (by linarith)
            linarith [mul_nonneg hw₀ hcr_base.le, mul_nonneg hw₁ hcr'.le]
        · have hzP : z ∈ P :=
            convexHull_min (by rintro _ (rfl | rfl | rfl) <;> assumption) hP_conv hz
          obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hws, rfl⟩ := (mem_tri B B' q z).mp hz
          refine ⟨hzP, ?_, ?_⟩
          · rw [cr_br p B B B' q w₀ w₁ w₂ hws, show cross p B B = 0 by exact cz2 _ _,
              show cross p B q = cross B q p by unfold cross; ring]
            have c2 : 0 ≤ cross p B B' := by
              have he : cross p B B' = py p * (xb' - xb) := by
                unfold cross; simp only [B, B', px_pt, py_pt]; ring
              rw [he]; exact mul_nonneg hyp0 (sub_nonneg.mpr (le_max_left _ _))
            linarith [mul_nonneg hw₁ c2, mul_nonneg hw₂ hcr_Bqp.le]
          · rw [cr_br q B' B B' q w₀ w₁ w₂ hws, show cross q B' B' = 0 by exact cz2 _ _,
              show cross q B' q = 0 by exact cz1 _ _,
              show cross q B' B = -cross B B' q by unfold cross; ring]
            linarith [mul_nonneg hw₀ hcr_base.le]
      · by_cases hmid : 0 ≤ cross B q z
        · refine Or.inl ?_
          rw [tri_p12, mt_pos hcr_Bqp]
          exact ⟨by rw [cs01]; linarith [hP_supp z hzP], hz1, hmid⟩
        · refine Or.inr ?_
          rw [mt_pos hcr_base]
          have hyz : 0 ≤ cross B B' z := by
            unfold cross; simp only [B, B', px_pt, py_pt, sub_self, zero_mul, sub_zero]
            exact mul_nonneg (sub_nonneg.mpr (hxb'_eq ▸ hadv.le)) (hP_y z hzP)
          exact ⟨by rw [cs01]; linarith, by rw [cs01]; linarith, hyz⟩
    have hall := (hLu.append (TriCut.single hr hcr_base.ne' hd_base) hdisj).cg_s hunion
    exact ⟨_, by simp only [List.length_append, List.length_singleton]; omega,
      by simp only [List.length_append, List.length_singleton]; omega, hall⟩
  · have hle : xbq ≤ xb := not_lt.mp hadv
    have hB'_eq : B' = B := by dsimp [B, B', xb']; rw [max_eq_left hle]
    have hBq_lo : r ≤ dist B q := by
      have hsq : r ^ 2 ≤ dist B q ^ 2 := by
        have h1 : r ^ 2 - py q ^ 2 ≤ (xb - px q) ^ 2 :=
          (Real.sq_sqrt hrq_nn).symm.trans_le
            (sq_le_sq' (by linarith [Real.sqrt_nonneg (r ^ 2 - py q ^ 2)]) (by linarith))
        have h2 : dist B q ^ 2 = (xb - px q) ^ 2 + py q ^ 2 := by
          rw [dsq_eq]; simp only [B, px_pt, py_pt]; ring
        linarith
      exact (sq_le_sq₀ hr.le dist_nonneg).mp hsq
    have hBq_sq_hi : dist B q ^ 2 ≤ (5 / 4) * r ^ 2 := by
      rw [dsq_eq]; simp only [B, px_pt, py_pt]
      linarith [(sq_le_sq₀ (by linarith) hr.le).mpr (show xb - px q ≤ r by linarith),
        (sq_le_sq₀ hyq0.le (by linarith)).mpr hyq1]
    obtain ⟨Ls, hLs1, hLs2, hLs⟩ := ct_stp hcr_Bqp.ne' hr
      hBq_lo hBq_sq_hi hBp_lo hBp_sq_hi (by rwa [dist_comm])
    have hset : tri B q p = {z ∈ P | 0 ≤ cross p B z ∧ cross q B' z ≤ 0} := by
      rw [hB'_eq]
      refine Set.Subset.antisymm ?_ fun z ⟨hzP, hz1, hz2⟩ => ?_
      · intro z hz
        have hzP : z ∈ P :=
          convexHull_min (by rintro _ (rfl | rfl | rfl) <;> assumption) hP_conv hz
        rw [mt_pos hcr_Bqp] at hz
        exact ⟨hzP, hz.2.1, by rw [cs01]; linarith [hz.2.2]⟩
      · rw [mt_pos hcr_Bqp]
        exact ⟨by rw [cs01]; linarith [hP_supp z hzP], hz1,
          by rw [cs01]; linarith⟩
    exact ⟨Ls, hLs1, hLs2, hLs.cg_s hset⟩
private lemma zip_edge {P : Set Plane} {r xM : ℝ} (hr : 0 < r)
    (hP_conv : Convex ℝ P) (hP_y : ∀ z ∈ P, 0 ≤ py z)
    (hbase_mem : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → pt x 0 ∈ P) (hxM1 : xM < 1)
    {m : ℕ} (g : Fin (m + 1) → Plane) (hg0 : g 0 = pt 0 0) (hgP : ∀ i, g i ∈ P)
    (hgx : ∀ i : Fin m, px (g i.castSucc) < px (g i.succ))
    (hgy_pos : ∀ i : Fin (m + 1), 0 < i.1 → 0 < py (g i))
    (hgy_hi : ∀ i : Fin (m + 1), py (g i) ≤ r / 2)
    (hg_supp : ∀ i : Fin m, ∀ z ∈ P, cross (g i.castSucc) (g i.succ) z ≤ 0)
    (hg_supp1 : ∀ i : Fin m, cross (g i.castSucc) (g i.succ) (pt 1 0) ≤ 0)
    (hg_xM : ∀ i : Fin m, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      px (lerp (g i.castSucc) (g i.succ) t) +
        Real.sqrt (r ^ 2 - py (lerp (g i.castSucc) (g i.succ) t) ^ 2) ≤ xM)
    (i : Fin m) (xb : ℝ)
    (hlo : px (g i.castSucc) + Real.sqrt (r ^ 2 - py (g i.castSucc) ^ 2) ≤ xb)
    (hhi : xb ≤ px (g i.castSucc) + r) (hM : xb ≤ xM) :
    ∃ (xb' : ℝ) (L : List (Plane × Plane × Plane)),
      xb ≤ xb' ∧
      px (g i.succ) + Real.sqrt (r ^ 2 - py (g i.succ) ^ 2) ≤ xb' ∧
      xb' ≤ px (g i.succ) + r ∧ xb' ≤ xM ∧
      1 ≤ L.length ∧
      (L.length : ℝ) ≤ 4 * (2 * (px (g i.succ) - px (g i.castSucc)) / r + 2) ∧
      TriCut {z ∈ P |
        0 ≤ cross (g i.castSucc) (pt xb 0) z ∧
        cross (g i.succ) (pt xb' 0) z ≤ 0} r L := by
  let u := g i.castSucc; let w := g i.succ; let K : ℕ := max 1 (Nat.ceil (2 * dist u w / r))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKr_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep_d : dist u w / (K : ℝ) ≤ r / 2 := by
    have hceil : 2 * dist u w / r ≤ (K : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
    rw [div_le_iff₀ hKr_pos]; linarith [(div_le_iff₀ hr).mp hceil]
  have hyu0 : 0 ≤ py u := by
    by_cases hi0 : i.1 = 0
    · simp [u, show i.castSucc = 0 from Fin.ext hi0, hg0, py_pt]
    · exact (hgy_pos i.castSucc (by dsimp; omega)).le
  have hyw_pos : 0 < py w := hgy_pos i.succ (Nat.succ_pos _)
  have hK_bound : (K : ℝ) ≤ 2 * (px w - px u) / r + 2 := by
    have hduw : dist u w ≤ (px w - px u) + r / 2 := by
      have h1 := d_le_add u w
      have h2 : |px u - px w| = px w - px u := by
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hgx i))]
      have h3 : |py u - py w| ≤ r / 2 :=
        abs_le.mpr ⟨by linarith [hgy_hi i.succ], by linarith [hgy_hi i.castSucc]⟩
      linarith
    have hx_le : 2 * dist u w / r ≤ 2 * (px w - px u) / r + 1 := by
      rw [div_le_iff₀ hr]
      have : (2 * (px w - px u) / r + 1) * r = 2 * (px w - px u) + r := by field_simp
      linarith
    have hceil_lt : (Nat.ceil (2 * dist u w / r) : ℝ) < 2 * dist u w / r + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hpos_dx : 0 < 2 * (px w - px u) / r := div_pos (by linarith [hgx i]) hr
    have hKe : K = 1 ∨ K = Nat.ceil (2 * dist u w / r) := max_choice _ _
    rcases hKe with hm1 | hm1
    · rw [hm1, Nat.cast_one]; linarith
    · rw [hm1]; linarith
  have hxu0 : 0 ≤ px u := by
    have h := (Fin.strictMono_iff_lt_succ (f := fun j => px (g j)).mpr hgx).monotone
      (Fin.zero_le i.castSucc)
    rwa [hg0, px_pt] at h
  have hcr_scale : ∀ s t : ℝ, ∀ z : Plane,
      cross (lerp u w s) (lerp u w t) z = (t - s) * cross u w z := fun s t z => by
    simp only [lerp, cross, px_add, py_add, px_smul, py_smul]; ring
  have hsub : ∀ k : ℕ, 1 ≤ k → k ≤ K →
      let qk := lerp u w ((k : ℝ) / (K : ℝ))
      ∃ (xbk : ℝ) (Lk : List (Plane × Plane × Plane)),
        xb ≤ xbk ∧
        px qk + Real.sqrt (r ^ 2 - py qk ^ 2) ≤ xbk ∧
        xbk ≤ px qk + r ∧ xbk ≤ xM ∧
        1 ≤ Lk.length ∧ Lk.length ≤ 4 * k ∧
        TriCut {z ∈ P |
          0 ≤ cross u (pt xb 0) z ∧ cross qk (pt xbk 0) z ≤ 0} r Lk := by
    intro k hk1; induction k with
    | zero => omega
    | succ k ih =>
      intro hkK
      let t1 : ℝ := (k : ℝ) / (K : ℝ); let t2 : ℝ := ((k + 1 : ℕ) : ℝ) / (K : ℝ)
      have ht1_0 : 0 ≤ t1 := by positivity
      have ht2_1 : t2 ≤ 1 := (div_le_one hKr_pos).mpr (by exact_mod_cast hkK)
      have ht12 : t1 < t2 := div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self k) hKr_pos
      let p1 := lerp u w t1; let p2 := lerp u w t2
      have hp1P : p1 ∈ P := hP_conv (hgP i.castSucc) (hgP i.succ) (by linarith) ht1_0 (by ring)
      have hp2P : p2 ∈ P :=
        hP_conv (hgP i.castSucc) (hgP i.succ) (by linarith) (by linarith) (by ring)
      have hdp12 : dist p1 p2 ≤ r / 2 := by
        have heq : p1 - p2 = (-(1 / (K : ℝ))) • (w - u) := by
          simp only [p1, p2, t1, t2, lerp, Nat.cast_add, Nat.cast_one, add_div]; module
        rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (one_div_pos.mpr hKr_pos), ← dist_eq_norm, dist_comm, one_div_mul_eq_div]
        exact hstep_d
      have hxp1 : 0 ≤ px p1 := by
        rw [px_lp]; exact add_nonneg (mul_nonneg (by linarith) hxu0)
          (mul_nonneg ht1_0 (hxu0.trans (hgx i).le))
      have hxp12 : px p1 < px p2 := by
        rw [px_lp, px_lp]; linarith [mul_pos (sub_pos.mpr ht12) (sub_pos.mpr (hgx i))]
      have hyp1_0 : 0 ≤ py p1 := by
        rw [py_lp]; exact add_nonneg (mul_nonneg (by linarith) hyu0) (mul_nonneg ht1_0 hyw_pos.le)
      have hyp1_1 : py p1 ≤ r / 2 := by
        rw [py_lp]; linarith [mul_nonneg (show 0 ≤ 1 - t1 by linarith)
          (sub_nonneg.mpr (hgy_hi i.castSucc)), mul_nonneg ht1_0 (sub_nonneg.mpr (hgy_hi i.succ))]
      have hyp2_0 : 0 < py p2 := by
        rw [py_lp]; linarith [mul_nonneg (show 0 ≤ 1 - t2 by linarith) hyu0,
          mul_pos (lt_of_le_of_lt ht1_0 ht12) hyw_pos]
      have hyp2_1 : py p2 ≤ r / 2 := by
        rw [py_lp]; linarith [mul_nonneg (sub_nonneg.mpr ht2_1)
          (sub_nonneg.mpr (hgy_hi i.castSucc)),
          mul_nonneg (show 0 ≤ t2 by linarith) (sub_nonneg.mpr (hgy_hi i.succ))]
      have hsupp_12 : ∀ z ∈ P, cross p1 p2 z ≤ 0 := fun z hz => by
        rw [hcr_scale]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (hg_supp i z hz)
      have hsupp1_12 : cross p1 p2 (pt 1 0) ≤ 0 := by
        rw [hcr_scale]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (hg_supp1 i)
      by_cases hk0 : k = 0
      · subst hk0
        have hp1_eq : p1 = u := by simp [p1, t1, lerp]
        obtain ⟨hb1, hb2, hb3, L1, hL1a, hL1b, hL1⟩ :=
          zip_step hr hP_conv hP_y hbase_mem hp1P hp2P hsupp_12 hsupp1_12
            hxp1 hxp12 hdp12 hyp1_0 hyp1_1 hyp2_0 hyp2_1
            (hp1_eq.symm ▸ hlo) (hp1_eq.symm ▸ hhi) hM hxM1
            (hg_xM i t2 (by linarith) ht2_1)
        rw [hp1_eq] at hL1; exact ⟨_, L1, le_max_left _ _, hb1, hb2, hb3, hL1a, by omega, hL1⟩
      · obtain ⟨xb1, L1, hxb_le, hb1, hb2, hb3, hL1a, hL1b, hL1⟩ := ih (by omega) (by omega)
        obtain ⟨hc1, hc2, hc3, L2, hL2a, hL2b, hL2⟩ :=
          zip_step hr hP_conv hP_y hbase_mem hp1P hp2P hsupp_12 hsupp1_12
            hxp1 hxp12 hdp12 hyp1_0 hyp1_1 hyp2_0 hyp2_1 hb1 hb2 hb3 hxM1
            (hg_xM i t2 (by linarith) ht2_1)
        set xb2 := max xb1 (px p2 + Real.sqrt (r ^ 2 - py p2 ^ 2))
        have ht1_pos : 0 < t1 := div_pos (Nat.cast_pos.mpr (by omega)) hKr_pos
        have hyp1_pos : 0 < py p1 := by
          rw [py_lp]; exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hyu0)
            (mul_pos ht1_pos hyw_pos)
        have hp1_ne : p1 ≠ pt xb1 0 := fun e =>
          hyp1_pos.ne' ((congrArg py e).trans (py_pt xb1 0))
        have hsub1 : {z ∈ P | 0 ≤ cross u (pt xb 0) z ∧ cross p1 (pt xb1 0) z ≤ 0} ⊆
            {z ∈ P | cross p1 (pt xb1 0) z ≤ 0} := fun _ hz => ⟨hz.1, hz.2.2⟩
        have hsub2 : {z ∈ P | 0 ≤ cross p1 (pt xb1 0) z ∧ cross p2 (pt xb2 0) z ≤ 0} ⊆
            {z ∈ P | 0 ≤ cross p1 (pt xb1 0) z} := fun _ hz => ⟨hz.1, hz.2.1⟩
        have hdisj := (dj_half P hp1_ne).mono (interior_mono hsub1) (interior_mono hsub2)
        have hxb1_gt : px p1 < xb1 := by have hs := h_sq hr hyp1_0 hyp1_1; linarith [hb1, hr]
        have hxb2_gt : px p2 < xb2 := by
          have hs := h_sq hr hyp2_0.le hyp2_1
          exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
        have hunion :
            {z ∈ P | 0 ≤ cross u (pt xb 0) z ∧ cross p1 (pt xb1 0) z ≤ 0} ∪
            {z ∈ P | 0 ≤ cross p1 (pt xb1 0) z ∧ cross p2 (pt xb2 0) z ≤ 0} =
            {z ∈ P | 0 ≤ cross u (pt xb 0) z ∧ cross p2 (pt xb2 0) z ≤ 0} := by
          ext z; simp only [Set.mem_union, Set.mem_ofPred]; constructor
          · rintro (⟨hzP, h1, h2⟩ | ⟨hzP, h1, h2⟩)
            · exact ⟨hzP, h1, (zip_half_mono hP_y hyp1_pos hyp2_0 hxp12
                (le_max_left _ _) hxb1_gt hxb2_gt (by linarith) hsupp_12 hsupp1_12 hzP).1 h2⟩
            · refine ⟨hzP, ?_, h2⟩
              by_cases hyuz : py u = 0
              · have hxb_gt : px u < xb := by
                  have hs := h_sq hr hyu0 (hgy_hi i.castSucc); linarith [hlo, hr]
                have : cross u (pt xb 0) z = (xb - px u) * py z := by
                  unfold cross; simp only [px_pt, py_pt, hyuz]; ring
                rw [this]; exact mul_nonneg (by linarith) (hP_y z hzP)
              · have hyu_p : 0 < py u := lt_of_le_of_ne hyu0 (Ne.symm hyuz)
                have hxb_gt : px u < xb := by
                  have hs := h_sq hr hyu0 (hgy_hi i.castSucc); linarith [hlo, hr]
                exact (zip_half_mono hP_y hyu_p hyp1_pos
                  (by
                    rw [px_lp]
                    linarith [mul_pos ht1_pos (sub_pos.mpr (hgx i))])
                  hxb_le hxb_gt hxb1_gt (hb3.trans_lt hxM1)
                  (fun q hq => by
                    have := hcr_scale 0 t1 q; simp only [lp0, sub_zero] at this
                    change cross u p1 q ≤ 0; rw [this]
                    exact mul_nonpos_of_nonneg_of_nonpos ht1_pos.le (hg_supp i q hq))
                  (by
                    have := hcr_scale 0 t1 (pt 1 0); simp only [lp0, sub_zero] at this
                    change cross u p1 (pt 1 0) ≤ 0; rw [this]
                    exact mul_nonpos_of_nonneg_of_nonpos ht1_pos.le (hg_supp1 i)) hzP).2 h1
          · rintro ⟨hzP, h1, h2⟩
            rcases le_total (cross p1 (pt xb1 0) z) 0 with hc | hc
            · exact Or.inl ⟨hzP, h1, hc⟩
            · exact Or.inr ⟨hzP, hc, h2⟩
        exact ⟨xb2, _, le_trans hxb_le (le_max_left _ _), hc1, hc2, hc3,
          by simp only [List.length_append]; omega,
          by simp only [List.length_append]; omega, (hL1.append hL2 hdisj).cg_s hunion⟩
  obtain ⟨xbK, LK, hxbK_ge, hb1, hb2, hb3, hLa, hLb, hL⟩ := hsub K hK1 le_rfl
  have hqK : lerp u w ((K : ℝ) / (K : ℝ)) = w := by rw [div_self hKr_pos.ne', lp1]
  rw [hqK] at hb1 hb2 hL
  have hLb_r : (LK.length : ℝ) ≤ 4 * (K : ℝ) := by exact_mod_cast hLb
  exact ⟨xbK, LK, hxbK_ge, hb1, hb2, hb3, hLa, by linarith, hL⟩
private lemma zip_chain {P : Set Plane} {r xM : ℝ} (hr : 0 < r)
    (hP_conv : Convex ℝ P) (hP_y : ∀ z ∈ P, 0 ≤ py z)
    (hbase_mem : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → pt x 0 ∈ P) (hr_xM : r ≤ xM) (hxM1 : xM < 1)
    {m : ℕ} (hm : 1 ≤ m) (g : Fin (m + 1) → Plane) (hg0 : g 0 = pt 0 0) (hgP : ∀ i, g i ∈ P)
    (hgx : ∀ i : Fin m, px (g i.castSucc) < px (g i.succ))
    (hgy_pos : ∀ i : Fin (m + 1), 0 < i.1 → 0 < py (g i))
    (hgy_hi : ∀ i : Fin (m + 1), py (g i) ≤ r / 2)
    (hg_supp : ∀ i : Fin m, ∀ z ∈ P, cross (g i.castSucc) (g i.succ) z ≤ 0)
    (hg_supp1 : ∀ i : Fin m, cross (g i.castSucc) (g i.succ) (pt 1 0) ≤ 0)
    (hg_xM : ∀ i : Fin m, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      px (lerp (g i.castSucc) (g i.succ) t) +
        Real.sqrt (r ^ 2 - py (lerp (g i.castSucc) (g i.succ) t) ^ 2) ≤ xM)
    (hgm_eq : px (g (Fin.last m)) + Real.sqrt (r ^ 2 - py (g (Fin.last m)) ^ 2) = xM) :
    ∃ L : List (Plane × Plane × Plane),
      1 ≤ L.length ∧
      (L.length : ℝ) ≤ 4 * (2 * px (g (Fin.last m)) / r + 2 * (m : ℝ)) ∧
      TriCut {z ∈ P | cross (g (Fin.last m)) (pt xM 0) z ≤ 0} r L := by
  have hedge := zip_edge hr hP_conv hP_y hbase_mem hxM1 g hg0 hgP hgx hgy_pos
    hgy_hi hg_supp hg_supp1 hg_xM
  have hchain : ∀ k : ℕ, 1 ≤ k → (hkm : k ≤ m) →
      let gk := g ⟨k, by omega⟩
      ∃ (xbk : ℝ) (Lk : List (Plane × Plane × Plane)),
        px gk + Real.sqrt (r ^ 2 - py gk ^ 2) ≤ xbk ∧
        xbk ≤ px gk + r ∧ xbk ≤ xM ∧
        1 ≤ Lk.length ∧
        (Lk.length : ℝ) ≤ 4 * (2 * px gk / r + 2 * (k : ℝ)) ∧
        TriCut {z ∈ P | cross gk (pt xbk 0) z ≤ 0} r Lk := by
    intro k hk1; induction k with
    | zero => omega
    | succ k ih =>
      intro hkm
      by_cases hk0 : k = 0
      · subst hk0
        let i0 : Fin m := ⟨0, by omega⟩
        have hg0' : g i0.castSucc = pt 0 0 := hg0
        obtain ⟨xb1, L1, _, hb1, hb2, hb3, hLa, hLb, hL⟩ := hedge i0 r
          (by rw [hg0', px_pt, py_pt]; simp [Real.sqrt_sq hr.le])
          (by rw [hg0', px_pt]; linarith) hr_xM
        have hset : {z ∈ P | 0 ≤ cross (g i0.castSucc) (pt r 0) z ∧
            cross (g i0.succ) (pt xb1 0) z ≤ 0} =
            {z ∈ P | cross (g ⟨1, by omega⟩) (pt xb1 0) z ≤ 0} := by
          ext z; simp only [Set.mem_ofPred, hg0']
          refine ⟨fun ⟨hzP, _, h2⟩ => ⟨hzP, h2⟩, fun ⟨hzP, h2⟩ => ⟨hzP, ?_, h2⟩⟩
          unfold cross; simp only [px_pt, py_pt]; linarith [mul_nonneg hr.le (hP_y z hzP)]
        rw [hg0', px_pt, sub_zero] at hLb
        exact ⟨xb1, L1, hb1, hb2, hb3, hLa, by simpa [i0] using hLb, hL.cg_s hset⟩
      · obtain ⟨xbk, Lk, hbk1, hbk2, hbk3, hLka, hLkb, hLk⟩ := ih (by omega) (by omega)
        let ik : Fin m := ⟨k, hkm⟩
        obtain ⟨xbk', Le, hxb_nd, hbe1, hbe2, hbe3, hLea, hLeb, hLe⟩ := hedge ik xbk hbk1 hbk2 hbk3
        have hya : 0 < py (g ik.castSucc) := hgy_pos ik.castSucc (by dsimp [ik]; omega)
        have hyb : 0 < py (g ik.succ) := hgy_pos ik.succ (Nat.succ_pos _)
        have hne : g ik.castSucc ≠ pt xbk 0 := fun e =>
          hya.ne' (by have := congrArg py e; rwa [py_pt] at this)
        have hsub2 : {z ∈ P | 0 ≤ cross (g ik.castSucc) (pt xbk 0) z ∧
            cross (g ik.succ) (pt xbk' 0) z ≤ 0} ⊆
            {z ∈ P | 0 ≤ cross (g ik.castSucc) (pt xbk 0) z} := fun _ hz => ⟨hz.1, hz.2.1⟩
        have hdisj := (dj_half P hne).mono_right (interior_mono hsub2)
        have hbk1' : px (g ik.castSucc) + Real.sqrt (r ^ 2 - py (g ik.castSucc) ^ 2) ≤ xbk := hbk1
        have hxa : px (g ik.castSucc) < xbk :=
          lt_of_lt_of_le (lt_add_of_pos_right _
            (lt_trans (half_pos hr) (h_sq hr hya.le (hgy_hi ik.castSucc)))) hbk1'
        have hxb : px (g ik.succ) < xbk' :=
          lt_of_lt_of_le (lt_add_of_pos_right _
            (lt_trans (half_pos hr) (h_sq hr hyb.le (hgy_hi ik.succ)))) hbe1
        have hunion :
            {z ∈ P | cross (g ik.castSucc) (pt xbk 0) z ≤ 0} ∪
            {z ∈ P | 0 ≤ cross (g ik.castSucc) (pt xbk 0) z ∧
              cross (g ik.succ) (pt xbk' 0) z ≤ 0} =
            {z ∈ P | cross (g ik.succ) (pt xbk' 0) z ≤ 0} := by
          ext z; simp only [Set.mem_union, Set.mem_ofPred]
          refine ⟨?_, fun ⟨hzP, h2⟩ =>
            (le_total (cross (g ik.castSucc) (pt xbk 0) z) 0).elim
              (fun hc => Or.inl ⟨hzP, hc⟩) (fun hc => Or.inr ⟨hzP, hc, h2⟩)⟩
          rintro (⟨hzP, h1⟩ | ⟨hzP, _, h2⟩)
          · exact ⟨hzP, (zip_half_mono hP_y hya hyb (hgx ik) hxb_nd hxa hxb
              (hbe3.trans_lt hxM1) (hg_supp ik) (hg_supp1 ik) hzP).1 h1⟩
          · exact ⟨hzP, h2⟩
        refine ⟨xbk', Lk ++ Le, hbe1, hbe2, hbe3,
          by simp only [List.length_append]; omega, ?_, (hLk.append hLe hdisj).cg_s hunion⟩
        rw [List.length_append, Nat.cast_add, Nat.cast_add, Nat.cast_one]
        change (Lk.length : ℝ) + (Le.length : ℝ) ≤ 4 * (2 * px (g ik.succ) / r + 2 * ((k : ℝ) + 1))
        have hLkb' : (Lk.length : ℝ) ≤ 4 * (2 * px (g ik.castSucc) / r + 2 * (k : ℝ)) := hLkb
        have : 2 * px (g ik.castSucc) / r + 2 * (px (g ik.succ) - px (g ik.castSucc)) / r =
            2 * px (g ik.succ) / r := by ring
        linarith
  obtain ⟨xbm, Lm, h1, _, h3, hLa, hLb, hL⟩ := hchain m hm le_rfl
  have hfin : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
  rw [hfin] at h1 hLb hL; rw [show xbm = xM from le_antisymm h3 (hgm_eq ▸ h1)] at hL
  exact ⟨Lm, hLa, hLb, hL⟩
private lemma arch_lh {k : ℕ} {P : Set Plane} {r xM uL : ℝ} (hr : 0 < r)
    (hP_conv : Convex ℝ P) (hP_y : ∀ z ∈ P, 0 ≤ py z)
    (hbase_mem : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → pt x 0 ∈ P)
    (C : Fin (k + 1) → Plane) (hC0 : C 0 = pt 0 0) (hCP : ∀ j, C j ∈ P)
    (hCx : ∀ j : Fin k, px (C j.castSucc) < px (C j.succ))
    (hCy_pos : ∀ j : Fin (k + 1), 0 < j.1 → j.1 < k → 0 < py (C j))
    (hCy_nn : ∀ j : Fin (k + 1), 0 ≤ py (C j)) (hCy_hi : ∀ j : Fin (k + 1), py (C j) ≤ r / 2)
    (hC_supp : ∀ j : Fin k, ∀ z ∈ P, cross (C j.castSucc) (C j.succ) z ≤ 0)
    (s : Fin k) (hΔx_ge : (5 / 2) * r ≤ px (C s.succ) - px (C s.castSucc))
    (hxM_lo : px (C s.castSucc) + (5 / 4) * r ≤ xM) (hr_xM : r ≤ xM) (hxM1 : xM < 1)
    (huL0 : 0 < uL) (huL1 : uL < 1) (hTL_y_pos : 0 < py (lerp (C s.castSucc) (C s.succ) uL))
    (hTL_xm : px (lerp (C s.castSucc) (C s.succ) uL) +
      Real.sqrt (r ^ 2 - py (lerp (C s.castSucc) (C s.succ) uL) ^ 2) = xM) :
    let TL := lerp (C s.castSucc) (C s.succ) uL
    ∃ L : List (Plane × Plane × Plane),
      1 ≤ L.length ∧
      (L.length : ℝ) ≤ 4 * (2 * px TL / r + 2 * ((s.1 + 1 : ℕ) : ℝ)) ∧
      TriCut {z ∈ P | cross TL (pt xM 0) z ≤ 0} r L := by
  intro TL
  have hCx_mono : StrictMono (fun j : Fin (k + 1) => px (C j)) :=
    Fin.strictMono_iff_lt_succ.mpr hCx
  have hTL_y_hi : py TL ≤ r / 2 := by
    dsimp [TL]; rw [py_lp]; nlinarith [hCy_hi s.castSucc, hCy_hi s.succ]
  have hTLP : TL ∈ P := hP_conv (hCP s.castSucc) (hCP s.succ)
    (sub_nonneg.mpr huL1.le) huL0.le (sub_add_cancel 1 uL)
  let mL : ℕ := s.1 + 1
  let gL (i : Fin (mL + 1)) : Plane :=
    @ite _ (i.1 ≤ s.1) (Classical.propDecidable _)
      (C ⟨min i.1 k, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) TL
  have hgL_le : ∀ i : Fin (mL + 1), i.1 ≤ s.1 → gL i = C ⟨i.1, by have := s.2; omega⟩ :=
    fun i hi => by
      simp only [gL, if_pos hi]; congr 1; exact Fin.ext (Nat.min_eq_left (by have := s.2; omega))
  have hgL_last : gL (Fin.last mL) = TL := if_neg (by dsimp [mL]; omega)
  have h1P : pt 1 0 ∈ P := hbase_mem 1 zero_le_one le_rfl
  obtain ⟨LL, hLL1, hLL2, hLL⟩ := zip_chain hr hP_conv hP_y hbase_mem hr_xM hxM1
    (show 1 ≤ mL by omega) gL
    (by rw [hgL_le 0 (Nat.zero_le _)]; exact hC0)
    (fun i => by
      by_cases hi : i.1 ≤ s.1
      · rw [hgL_le i hi]; exact hCP _
      · rw [show i = Fin.last mL from Fin.ext (by dsimp [mL] at *; omega), hgL_last]; exact hTLP)
    (fun i => by
      by_cases hi : i.1 < s.1
      · rw [hgL_le i.castSucc (by dsimp; omega), hgL_le i.succ (by dsimp; omega)]
        exact hCx ⟨i.1, by have := s.2; omega⟩
      · have heq : i.1 = s.1 := by dsimp [mL] at *; omega
        rw [hgL_le i.castSucc (by dsimp; omega),
          show i.succ = Fin.last mL from Fin.ext (by dsimp [mL]; omega), hgL_last,
          show (⟨i.castSucc.1, _⟩ : Fin (k + 1)) = s.castSucc from Fin.ext heq]
        simp only [TL, px_lp]; linarith [mul_pos huL0 (sub_pos.mpr (hCx s))])
    (fun i hi0 => by
      by_cases hi : i.1 ≤ s.1
      · rw [hgL_le i hi]; exact hCy_pos _ hi0 (Nat.lt_of_le_of_lt hi s.2)
      · rw [show i = Fin.last mL from Fin.ext (by dsimp [mL] at *; omega), hgL_last]
        exact hTL_y_pos)
    (fun i => by
      by_cases hi : i.1 ≤ s.1
      · rw [hgL_le i hi]; exact hCy_hi _
      · rw [show i = Fin.last mL from Fin.ext (by dsimp [mL] at *; omega), hgL_last]
        exact hTL_y_hi)
    (fun i z hzP => by
      by_cases hi : i.1 < s.1
      · rw [hgL_le i.castSucc (by dsimp; omega), hgL_le i.succ (by dsimp; omega)]
        exact hC_supp ⟨i.1, by have := s.2; omega⟩ z hzP
      · have heq : i.1 = s.1 := by dsimp [mL] at *; omega
        rw [hgL_le i.castSucc (by dsimp; omega),
          show i.succ = Fin.last mL from Fin.ext (by dsimp [mL]; omega), hgL_last,
          show (⟨i.castSucc.1, _⟩ : Fin (k + 1)) = s.castSucc from Fin.ext heq,
          show cross (C s.castSucc) TL z = uL * cross (C s.castSucc) (C s.succ) z by
            simp only [TL, lerp, cross, px_add, py_add, px_smul, py_smul]; ring]
        exact mul_nonpos_of_nonneg_of_nonpos huL0.le (hC_supp s z hzP))
    (fun i => by
      by_cases hi : i.1 < s.1
      · rw [hgL_le i.castSucc (by dsimp; omega), hgL_le i.succ (by dsimp; omega)]
        exact hC_supp ⟨i.1, by have := s.2; omega⟩ (pt 1 0) h1P
      · have heq : i.1 = s.1 := by dsimp [mL] at *; omega
        rw [hgL_le i.castSucc (by dsimp; omega),
          show i.succ = Fin.last mL from Fin.ext (by dsimp [mL]; omega), hgL_last,
          show (⟨i.castSucc.1, _⟩ : Fin (k + 1)) = s.castSucc from Fin.ext heq,
          show cross (C s.castSucc) TL (pt 1 0) = uL * cross (C s.castSucc) (C s.succ) (pt 1 0) by
            simp only [TL, lerp, cross, px_add, py_add, px_smul, py_smul]; ring]
        exact mul_nonpos_of_nonneg_of_nonpos huL0.le (hC_supp s (pt 1 0) h1P))
    (fun i t ht0 ht1 => by
      by_cases hi : i.1 < s.1
      · rw [hgL_le i.castSucc (by dsimp; omega), hgL_le i.succ (by dsimp; omega)]
        let q := lerp (C ⟨i.1, by have := s.2; omega⟩) (C ⟨i.1 + 1, by have := s.2; omega⟩) t
        have h1 : px (C ⟨i.1, by have := s.2; omega⟩) ≤ px (C s.castSucc) :=
          hCx_mono.monotone (Fin.mk_le_mk.mpr (Nat.le_of_lt hi))
        have h2 : px (C ⟨i.1 + 1, by have := s.2; omega⟩) ≤ px (C s.castSucc) :=
          hCx_mono.monotone (Fin.mk_le_mk.mpr hi)
        have hqx : px q ≤ px (C s.castSucc) := by
          dsimp [q]; rw [px_lp]; linarith [mul_le_mul_of_nonneg_left h2 ht0,
            mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht1)]
        have hsq : Real.sqrt (r ^ 2 - py q ^ 2) ≤ r :=
          Real.sqrt_le_iff.mpr ⟨hr.le, sub_le_self _ (sq_nonneg _)⟩
        change px q + Real.sqrt (r ^ 2 - py q ^ 2) ≤ xM; linarith
      · have heq : i.1 = s.1 := by dsimp [mL] at *; omega
        rw [hgL_le i.castSucc (by dsimp; omega),
          show i.succ = Fin.last mL from Fin.ext (by dsimp [mL]; omega), hgL_last,
          show (⟨i.castSucc.1, _⟩ : Fin (k + 1)) = s.castSucc from Fin.ext heq]
        let q := lerp (C s.castSucc) TL t
        have hdx : px TL - px q = (1 - t) * uL * (px (C s.succ) - px (C s.castSucc)) := by
          simp only [q, TL, px_lp]; ring
        have heqy : py TL - py q = (1 - t) * uL * (py (C s.succ) - py (C s.castSucc)) := by
          simp only [q, TL, py_lp]; ring
        have habs_y : |py (C s.succ) - py (C s.castSucc)| ≤ r / 2 := abs_le.mpr
          ⟨by linarith [hCy_nn s.succ, hCy_hi s.castSucc],
           by linarith [hCy_nn s.castSucc, hCy_hi s.succ]⟩
        have htu : 0 ≤ (1 - t) * uL := mul_nonneg (sub_nonneg.mpr ht1) huL0.le
        refine (zip_slope (p0 := q) (p1 := TL) hr
          (by rw [py_lp]; linarith [mul_nonneg (sub_nonneg.mpr ht1) (hCy_nn s.castSucc),
            mul_nonneg ht0 hTL_y_pos.le])
          (by rw [py_lp]; have m1 := mul_le_mul_of_nonneg_left (hCy_hi s.castSucc)
                (sub_nonneg.mpr ht1)
              linarith [m1, mul_le_mul_of_nonneg_left hTL_y_hi ht0])
          hTL_y_pos.le hTL_y_hi (by rw [hdx]; exact mul_nonneg htu (sub_pos.mpr (hCx s)).le)
          ?_).trans_eq hTL_xm
        rw [heqy, abs_mul, abs_of_nonneg htu, hdx]
        linarith [mul_le_mul_of_nonneg_left habs_y htu, mul_le_mul_of_nonneg_left hΔx_ge htu])
    (by rw [hgL_last]; exact hTL_xm)
  rw [hgL_last] at hLL2 hLL; exact ⟨LL, hLL1, hLL2, hLL⟩
private lemma arch_rh {k : ℕ} {P : Set Plane} {r xM uR : ℝ} (hr : 0 < r)
    (hP_conv : Convex ℝ P) (hP_y : ∀ z ∈ P, 0 ≤ py z)
    (hbase_mem : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → pt x 0 ∈ P)
    (C : Fin (k + 1) → Plane) (hCk : C (Fin.last k) = pt 1 0) (hCP : ∀ j, C j ∈ P)
    (hCx : ∀ j : Fin k, px (C j.castSucc) < px (C j.succ))
    (hCy_pos : ∀ j : Fin (k + 1), 0 < j.1 → j.1 < k → 0 < py (C j))
    (hCy_nn : ∀ j : Fin (k + 1), 0 ≤ py (C j)) (hCy_hi : ∀ j : Fin (k + 1), py (C j) ≤ r / 2)
    (hC_supp : ∀ j : Fin k, ∀ z ∈ P, cross (C j.castSucc) (C j.succ) z ≤ 0)
    (s : Fin k) (hΔx_ge : (5 / 2) * r ≤ px (C s.succ) - px (C s.castSucc))
    (hxM_hi : xM + (5 / 4) * r ≤ px (C s.succ)) (hr_xM' : r ≤ 1 - xM) (hxM0 : 0 < xM)
    (huR0 : 0 < uR) (huR1 : uR < 1)
    (hTR_y_pos : 0 < py (lerp (C s.castSucc) (C s.succ) uR))
    (hTR_xm : (1 - px (lerp (C s.castSucc) (C s.succ) uR)) +
      Real.sqrt (r ^ 2 - py (lerp (C s.castSucc) (C s.succ) uR) ^ 2) = 1 - xM) :
    let TR := lerp (C s.castSucc) (C s.succ) uR
    ∃ L : List (Plane × Plane × Plane),
      1 ≤ L.length ∧
      (L.length : ℝ) ≤ 4 * (2 * (1 - px TR) / r + 2 * ((k - s.1 : ℕ) : ℝ)) ∧
      TriCut {z ∈ P | cross (pt xM 0) TR z ≤ 0} r L := by
  intro TR
  have hs_lt : s.1 < k := s.2
  let P' : Set Plane := refX '' P
  have hpx_refX : ∀ p, px (refX p) = 1 - px p := fun _ => rfl
  have hpy_refX : ∀ p, py (refX p) = py p := fun _ => rfl
  let C' (j : Fin (k + 1)) : Plane := refX (C ⟨k - j.1, by omega⟩)
  let s' : Fin k := ⟨k - 1 - s.1, by omega⟩
  have hs'0 : C' s'.castSucc = refX (C s.succ) :=
    congrArg refX (congrArg C (Fin.ext (by dsimp [s']; omega)))
  have hs'1 : C' s'.succ = refX (C s.castSucc) :=
    congrArg refX (congrArg C (Fin.ext (by dsimp [s']; omega)))
  have hTR' : lerp (C' s'.castSucc) (C' s'.succ) (1 - uR) = refX TR := by
    rw [hs'0, hs'1]; apply pt_ext <;>
      (simp only [TR, px_lp, py_lp, hpx_refX, hpy_refX]; ring)
  have hmR_eq : s'.1 + 1 = k - s.1 := by dsimp [s']; omega
  obtain ⟨LR₀, hLR1, hLR2, hLR₀⟩ := arch_lh hr
    (hP_conv.affine_image (refX : Plane →ᵃ[ℝ] Plane))
    (by rintro _ ⟨z, hz, rfl⟩; exact hP_y z hz)
    (fun x hx0 hx1 => ⟨pt (1 - x) 0, hbase_mem (1 - x) (by linarith) (by linarith),
      pt_ext (by simp [hpx_refX, px_pt]) (by simp [hpy_refX, py_pt])⟩)
    C'
    (by
      rw [show C' 0 = refX (C (Fin.last k)) from
        congrArg refX (congrArg C (Fin.ext (Nat.sub_zero k))), hCk]
      exact pt_ext (by simp [hpx_refX, px_pt]) (by simp [hpy_refX, py_pt]))
    (fun j => ⟨C ⟨k - j.1, by omega⟩, hCP _, rfl⟩)
    (fun j => by
      have hj : j.1 < k := j.2
      have h0 := hCx ⟨k - 1 - j.1, by omega⟩
      have e1 : C' j.castSucc = refX (C (⟨k - 1 - j.1, by omega⟩ : Fin k).succ) :=
        congrArg refX (congrArg C (Fin.ext (by dsimp; omega)))
      have e2 : C' j.succ = refX (C (⟨k - 1 - j.1, by omega⟩ : Fin k).castSucc) :=
        congrArg refX (congrArg C (Fin.ext (by dsimp; omega)))
      rw [e1, e2, hpx_refX, hpx_refX]; linarith)
    (fun j hj0 hjk => by
      have hj : j.1 < k + 1 := j.2
      exact hCy_pos ⟨k - j.1, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    (fun j => hCy_nn ⟨k - j.1, by omega⟩)
    (fun j => hCy_hi ⟨k - j.1, by omega⟩)
    (fun j => by
      have hj : j.1 < k := j.2
      rintro _ ⟨z, hzP, rfl⟩
      have h0 := hC_supp ⟨k - 1 - j.1, by omega⟩ z hzP
      have e1 : C' j.castSucc = refX (C (⟨k - 1 - j.1, by omega⟩ : Fin k).succ) :=
        congrArg refX (congrArg C (Fin.ext (by dsimp; omega)))
      have e2 : C' j.succ = refX (C (⟨k - 1 - j.1, by omega⟩ : Fin k).castSucc) :=
        congrArg refX (congrArg C (Fin.ext (by dsimp; omega)))
      change cross (C' j.castSucc) (C' j.succ) (refX z) ≤ 0
      rw [e1, e2, cr_refX, cs01]; linarith)
    s' (by rw [hs'0, hs'1, hpx_refX, hpx_refX]; linarith)
    (by rw [hs'0, hpx_refX]; linarith) hr_xM' (by linarith)
    (sub_pos.mpr huR1) (by linarith) (by rw [hTR', hpy_refX]; exact hTR_y_pos)
    (by rw [hTR', hpx_refX, hpy_refX]; exact hTR_xm)
  rw [hTR', hmR_eq, hpx_refX] at hLR2; rw [hTR'] at hLR₀
  have hR_img : {z' ∈ P' | cross (refX TR) (pt (1 - xM) 0) z' ≤ 0} =
      refX '' {z ∈ P | cross (pt xM 0) TR z ≤ 0} := by
    rw [show pt (1 - xM) 0 = refX (pt xM 0) from
      pt_ext (by simp [hpx_refX, px_pt]) (by simp [hpy_refX, py_pt])]
    ext z'; simp only [P', Set.mem_ofPred, Set.mem_image]
    exact ⟨fun ⟨⟨z, hzP, ez⟩, hle⟩ =>
        ⟨z, ⟨hzP, by rw [← ez, cr_refX, cs01] at hle; linarith⟩, ez⟩,
      fun ⟨z, ⟨hzP, hle⟩, ez⟩ =>
        ⟨⟨z, hzP, ez⟩, by rw [← ez, cr_refX, cs01]; linarith⟩⟩
  change TriCut {z' ∈ P' | cross (refX TR) (pt (1 - xM) 0) z' ≤ 0} r LR₀ at hLR₀
  rw [hR_img] at hLR₀
  have hLR := hLR₀.map_isometry refX dist_refX
  exact ⟨_, by rwa [List.length_map], by rwa [List.length_map], hLR⟩
private lemma arch_mc {r xM : ℝ} (hr : 0 < r) {TL TR : Plane}
    (hTLy : 0 < py TL) (hTRy : 0 < py TR) (hTLx : px TL < xM) (hTRx : xM < px TR)
    (hdL : dist (pt xM 0) TL = r) (hdR : dist (pt xM 0) TR = r) :
    0 < cross (pt xM 0) TR TL ∧
    ∃ L : List (Plane × Plane × Plane),
      1 ≤ L.length ∧ L.length ≤ 2 ∧ TriCut (tri (pt xM 0) TR TL) r L := by
  have hcr : 0 < cross (pt xM 0) TR TL := by
    unfold cross; simp only [px_pt, py_pt, sub_zero]
    linarith [mul_pos (sub_pos.mpr hTRx) hTLy, mul_pos hTRy (sub_pos.mpr hTLx)]
  have hlt2 : dist TR TL < 2 * r := by
    have h1 := dist_triangle TR (pt xM 0) TL
    rw [dist_comm TR (pt xM 0), hdR, hdL] at h1
    refine lt_of_le_of_ne (by linarith) fun heq => ?_
    have sL : (xM - px TL) ^ 2 + py TL ^ 2 = r ^ 2 := by
      have := congrArg (· ^ 2) hdL; rw [dsq_eq] at this
      simp only [px_pt, py_pt] at this; linarith
    have sR : (px TR - xM) ^ 2 + py TR ^ 2 = r ^ 2 := by
      have := congrArg (· ^ 2) hdR; rw [dsq_eq] at this
      simp only [px_pt, py_pt] at this; linarith
    have hsq : dist TR TL ^ 2 < (2 * r) ^ 2 := by
      rw [dsq_eq]
      have hpos : 0 < (py TL + py TR) ^ 2 := sq_pos_of_pos (add_pos hTLy hTRy)
      have hnn : 0 ≤ ((px TR - xM) - (xM - px TL)) ^ 2 := sq_nonneg _
      linarith [show (px TR - px TL) ^ 2 + (py TR - py TL) ^ 2 =
        2 * ((xM - px TL) ^ 2 + py TL ^ 2) + 2 * ((px TR - xM) ^ 2 + py TR ^ 2) -
        ((px TR - xM) - (xM - px TL)) ^ 2 - (py TL + py TR) ^ 2 by ring]
    rw [heq] at hsq; exact lt_irrefl _ hsq
  exact ⟨hcr, cut_tri_1eq hcr.ne' hr hlt2 hdR ((dist_comm TL _).trans_le hdL.le)⟩
private lemma arch_glue {P : Set Plane} {r xM : ℝ} {TL TR : Plane} (hP_y : ∀ z ∈ P, 0 ≤ py z)
    (hTL_y : 0 < py TL) (hTR_y : 0 < py TR) (hTL_x : px TL < xM) (hTR_x : xM < px TR)
    {LL Lm LR : List (Plane × Plane × Plane)}
    (hLL : TriCut {z ∈ P | cross TL (pt xM 0) z ≤ 0} r LL)
    (hLm : TriCut {z ∈ P | 0 ≤ cross TL (pt xM 0) z ∧ 0 ≤ cross (pt xM 0) TR z} r Lm)
    (hLR : TriCut {z ∈ P | cross (pt xM 0) TR z ≤ 0} r LR) :
    TriCut P r ((LL ++ Lm) ++ LR) := by
  let BM : Plane := pt xM 0
  have hTL_ne : TL ≠ BM := fun e => hTL_y.ne' (by simpa [BM, py_pt] using congrArg py e)
  have hTR_ne : BM ≠ TR := fun e => hTR_y.ne' (by simpa [BM, py_pt] using (congrArg py e).symm)
  have hm0 : {w ∈ P | 0 ≤ cross TL BM w ∧ 0 ≤ cross BM TR w} ⊆ {w ∈ P | 0 ≤ cross TL BM w} :=
    fun _ h => ⟨h.1, h.2.1⟩
  have hLM := hLL.append hLm ((dj_half P hTL_ne).mono_right (interior_mono hm0))
  have hsub : {z ∈ P | cross TL BM z ≤ 0} ∪
      {z ∈ P | 0 ≤ cross TL BM z ∧ 0 ≤ cross BM TR z} ⊆ {z ∈ P | 0 ≤ cross BM TR z} := by
    rintro z (⟨hzP, hle⟩ | ⟨hzP, _, hge⟩)
    · refine ⟨hzP, ?_⟩
      have hyz : 0 ≤ py z := hP_y z hzP
      unfold cross at hle ⊢; simp only [BM, px_pt, py_pt] at hle ⊢
      have hxz : px z ≤ xM := by
        by_contra hgt; linarith [mul_nonneg (sub_pos.mpr hTL_x).le hyz,
          mul_pos hTL_y (show 0 < px z - xM by linarith)]
      linarith [mul_nonneg (sub_pos.mpr hTR_x).le hyz,
        mul_nonpos_of_nonneg_of_nonpos hTR_y.le (sub_nonpos.mpr hxz)]
    · exact ⟨hzP, hge⟩
  refine (hLM.append hLR ((dj_half P hTR_ne).symm.mono_left (interior_mono hsub))).cg_s
    (Set.ext fun z => ⟨?_, fun hzP => ?_⟩)
  · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  · rcases le_total (cross TL BM z) 0 with h1 | h1
    · exact Or.inl (Or.inl ⟨hzP, h1⟩)
    · rcases le_total 0 (cross BM TR z) with h2 | h2
      · exact Or.inl (Or.inr ⟨hzP, h1, h2⟩)
      · exact Or.inr ⟨hzP, h2⟩
private lemma arch_zip {n k : ℕ} (hn : 3 ≤ n) (hk2 : 2 ≤ k) (hkn : k < n)
    (C : Fin (k + 1) → Plane) (hC0 : C 0 = pt 0 0) (hCk : C (Fin.last k) = pt 1 0)
    (hCx : ∀ j : Fin k, px (C j.castSucc) < px (C j.succ))
    (hCy_pos : ∀ j : Fin (k + 1), 0 < j.1 → j.1 < k → 0 < py (C j))
    (hCy_hi : ∀ j : Fin (k + 1), py (C j) ≤ (2 / (5 * (n : ℝ))) / 2)
    (hC_cw : ∀ i j l : Fin (k + 1), i < j → j < l → cross (C i) (C j) (C l) < 0) :
    let r : ℝ := 2 / (5 * (n : ℝ))
    ∃ L : List (Plane × Plane × Plane),
      1 ≤ L.length ∧ (L.length : ℝ) ≤ 4 * (5 * (n : ℝ) + 2 * (k : ℝ) + 2) + 2 ∧
      TriCut (convexHull ℝ (Set.range C)) r L := by
  intro r
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr : 0 < r := by dsimp [r]; positivity
  let P := convexHull ℝ (Set.range C)
  have hP_conv : Convex ℝ P := convex_convexHull ℝ _
  have hCy_nn : ∀ j : Fin (k + 1), 0 ≤ py (C j) := fun j => by
    by_cases hj0 : j.1 = 0
    · simp [show j = 0 from Fin.ext hj0, hC0, py_pt]
    · by_cases hjk : j.1 = k
      · simp [show j = Fin.last k from Fin.ext hjk, hCk, py_pt]
      · exact (hCy_pos j (by omega) (by omega)).le
  have hP_y : ∀ z ∈ P, 0 ≤ py z := convexHull_min (by rintro _ ⟨j, rfl⟩; exact hCy_nn j)
    (fun _ hx _ hy _ _ ha hb _ => add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))
  have hbase_mem : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → pt x 0 ∈ P := fun x hx0 hx1 => by
    rw [show pt x 0 = (1 - x) • C 0 + x • C (Fin.last k) by
      rw [hC0, hCk]; apply pt_ext <;> simp [px_pt, py_pt, px_add, py_add, px_smul, py_smul]]
    exact hP_conv (subset_convexHull ℝ _ ⟨0, rfl⟩) (subset_convexHull ℝ _ ⟨Fin.last k, rfl⟩)
      (by linarith) hx0 (by ring)
  have hC_supp : ∀ j : Fin k, ∀ z ∈ P, cross (C j.castSucc) (C j.succ) z ≤ 0 := fun j =>
    convexHull_min (by
      rintro _ ⟨l, rfl⟩
      change cross (C j.castSucc) (C j.succ) (C l) ≤ 0
      by_cases hlj : l.1 ≤ j.1
      · by_cases heq : l.1 = j.1
        · rw [show l = j.castSucc from Fin.ext heq]; exact le_of_eq (by unfold cross; ring)
        · rw [cr_cyc]; exact (hC_cw l j.castSucc j.succ
            (show l.1 < j.1 by omega) (Nat.lt_succ_self j.1)).le
      · by_cases heq : l.1 = j.1 + 1
        · rw [show l = j.succ from Fin.ext heq]; exact le_of_eq (by unfold cross; ring)
        · exact (hC_cw j.castSucc j.succ l
            (Nat.lt_succ_self j.1) (show j.1 + 1 < l.1 by omega)).le)
      (fun x hx y hy a b ha hb hab => by
        change cross (C j.castSucc) (C j.succ) (a • x + b • y) ≤ 0
        rw [show cross (C j.castSucc) (C j.succ) (a • x + b • y) =
            a * cross (C j.castSucc) (C j.succ) x + b * cross (C j.castSucc) (C j.succ) y by
          rw [show b = 1 - a by linarith]
          unfold cross; simp only [px_add, py_add, px_smul, py_smul]; ring]
        exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx)
          (mul_nonpos_of_nonneg_of_nonpos hb hy))
  obtain ⟨s, _, hs_max⟩ := (Finset.univ : Finset (Fin k)).exists_max_image
    (fun j => px (C j.succ) - px (C j.castSucc)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let Δx : ℝ := px (C s.succ) - px (C s.castSucc)
  have hΔx_ge : (5 / 2) * r ≤ Δx := by
    have hsum : (1 : ℝ) ≤ (k : ℝ) * Δx := by
      have hg : ∀ m : ℕ, (hm : m ≤ k) → px (C ⟨m, by omega⟩) - px (C 0) ≤ (m : ℝ) * Δx := by
        intro m; induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm; push_cast
          have h1 := ih (Nat.le_of_succ_le hm)
          have h2 : px (C ⟨m + 1, by omega⟩) - px (C ⟨m, by omega⟩) ≤ Δx :=
            hs_max ⟨m, hm⟩ (Finset.mem_univ _)
          linarith
      have hk0 := hg k le_rfl
      rwa [show (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k from rfl,
        hCk, hC0, px_pt, px_pt, sub_zero] at hk0
    have hknr : (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
    have h1 : (5 / 2) * r * (n : ℝ) = 1 := by dsimp [r]; field_simp
    have h2 : (k : ℝ) * Δx < (n : ℝ) * Δx := mul_lt_mul_of_pos_right hknr (sub_pos.mpr (hCx s))
    exact le_of_lt
      (lt_of_mul_lt_mul_right (show (5 / 2) * r * (n : ℝ) < Δx * (n : ℝ) by linarith) hn_pos.le)
  have hCx_mono : StrictMono (fun j : Fin (k + 1) => px (C j)) := Fin.strictMono_iff_lt_succ.mpr hCx
  let xM : ℝ := (px (C s.castSucc) + px (C s.succ)) / 2; let BM : Plane := pt xM 0
  let TM : Plane := lerp (C s.castSucc) (C s.succ) (1 / 2)
  have hxM_lo : px (C s.castSucc) + (5 / 4) * r ≤ xM := by dsimp [xM, Δx] at *; linarith
  have hxM_hi : xM + (5 / 4) * r ≤ px (C s.succ) := by dsimp [xM, Δx] at *; linarith
  have hpx_0 : 0 ≤ px (C s.castSucc) := by
    have h := hCx_mono.monotone (Fin.zero_le s.castSucc); rwa [hC0, px_pt] at h
  have hpx_1 : px (C s.succ) ≤ 1 := by
    have h := hCx_mono.monotone (Fin.le_last s.succ); rwa [hCk, px_pt] at h
  have hr_xM : r ≤ xM := by linarith
  have hxM1 : xM < 1 := by linarith
  have hr_xM' : r ≤ 1 - xM := by linarith
  have hedge_y_pos : ∀ u : ℝ, 0 < u → u < 1 → 0 < py (lerp (C s.castSucc) (C s.succ) u) :=
    fun u hu0 hu1 => by
      rw [py_lp]; have h1 := hCy_nn s.castSucc; have h2 := hCy_nn s.succ
      by_cases hs0 : s.1 = 0
      · linarith [mul_nonneg (sub_nonneg.mpr hu1.le) h1,
          mul_pos hu0 (hCy_pos s.succ (by dsimp; omega) (by dsimp; omega))]
      · linarith [mul_nonneg hu0.le h2, mul_pos (sub_pos.mpr hu1)
          (hCy_pos s.castSucc (by dsimp; omega) (by dsimp; omega))]
  have hd_TM : dist BM TM < r := by
    have hTM_p : 0 < py TM := hedge_y_pos (1 / 2) (by norm_num) (by norm_num)
    have hTM_h : py TM ≤ r / 2 := by rw [py_lp]; linarith [hCy_hi s.castSucc, hCy_hi s.succ]
    have hsq : dist BM TM ^ 2 = py TM ^ 2 := by
      rw [dsq_eq]; simp only [BM, TM, px_pt, py_pt, px_lp, xM]; ring
    exact (sq_lt_sq₀ dist_nonneg hr.le).mp
      (hsq.trans_lt ((sq_lt_sq₀ hTM_p.le hr.le).mpr (by linarith)))
  obtain ⟨aL, haL0, haL1, hd_TL⟩ := ldist_eq hd_TM (by
    have := (abs_le.mp (apx BM (C s.castSucc))).2; simp only [BM, px_pt] at this; linarith)
  obtain ⟨aR, haR0, haR1, hd_TR⟩ := ldist_eq hd_TM (by
    have := (abs_le.mp (apx (C s.succ) BM)).2
    rw [dist_comm] at this; simp only [BM, px_pt] at this; linarith)
  let uL : ℝ := (1 - aL) / 2; let uR : ℝ := (1 + aR) / 2
  have huL0 : 0 < uL := by dsimp [uL]; linarith
  have huL_half : uL < 1 / 2 := by dsimp [uL]; linarith
  have huR_half : 1 / 2 < uR := by dsimp [uR]; linarith
  have huR1 : uR < 1 := by dsimp [uR]; linarith
  let TL : Plane := lerp (C s.castSucc) (C s.succ) uL
  let TR : Plane := lerp (C s.castSucc) (C s.succ) uR
  rw [show lerp TM (C s.castSucc) aL = TL by simp only [TM, TL, uL, lerp]; module] at hd_TL
  rw [show lerp TM (C s.succ) aR = TR by simp only [TM, TR, uR, lerp]; module] at hd_TR
  have hTL_y_pos : 0 < py TL := hedge_y_pos uL huL0 (by linarith)
  have hTR_y_pos : 0 < py TR := hedge_y_pos uR (by linarith) huR1
  have hTL_x_lt : px TL < xM := by
    simp only [TL, px_lp, xM]; linarith [mul_pos (sub_pos.mpr huL_half) (sub_pos.mpr (hCx s))]
  have hTR_x_gt : xM < px TR := by
    simp only [TR, px_lp, xM]; linarith [mul_pos (sub_pos.mpr huR_half) (sub_pos.mpr (hCx s))]
  have hTL_xm : px TL + Real.sqrt (r ^ 2 - py TL ^ 2) = xM := by
    have sL : (xM - px TL) ^ 2 + py TL ^ 2 = r ^ 2 := by
      have := congrArg (· ^ 2) hd_TL; rw [dsq_eq] at this
      simp only [BM, px_pt, py_pt] at this; linarith
    rw [show r ^ 2 - py TL ^ 2 = (xM - px TL) ^ 2 by linear_combination -sL,
      Real.sqrt_sq (sub_nonneg.mpr hTL_x_lt.le)]; ring
  have hTR_xm : (1 - px TR) + Real.sqrt (r ^ 2 - py TR ^ 2) = 1 - xM := by
    have sR : (px TR - xM) ^ 2 + py TR ^ 2 = r ^ 2 := by
      have := congrArg (· ^ 2) hd_TR; rw [dsq_eq] at this
      simp only [BM, px_pt, py_pt] at this; linarith
    rw [show r ^ 2 - py TR ^ 2 = (px TR - xM) ^ 2 by linear_combination -sR,
      Real.sqrt_sq (sub_nonneg.mpr hTR_x_gt.le)]; ring
  obtain ⟨hcr_mid, Lmid, hLm1, hLm2, hLmid⟩ :=
    arch_mc hr hTL_y_pos hTR_y_pos hTL_x_lt hTR_x_gt hd_TL hd_TR
  have hs0P : C s.castSucc ∈ P := subset_convexHull ℝ _ ⟨s.castSucc, rfl⟩
  have hs1P : C s.succ ∈ P := subset_convexHull ℝ _ ⟨s.succ, rfl⟩
  have hTLP : TL ∈ P := hP_conv hs0P hs1P (by linarith) huL0.le (sub_add_cancel 1 uL)
  have hTRP : TR ∈ P := hP_conv hs0P hs1P (by linarith) (by linarith) (sub_add_cancel 1 uR)
  have hBMP : BM ∈ P := hbase_mem xM (hr.le.trans hr_xM) hxM1.le
  have hmid_set : tri BM TR TL = {z ∈ P | 0 ≤ cross TL BM z ∧ 0 ≤ cross BM TR z} :=
    Set.Subset.antisymm (fun z hz =>
      ⟨convexHull_min (by rintro _ (rfl | rfl | rfl) <;> assumption) hP_conv hz,
        ((mt_pos hcr_mid z).mp hz).2.1, ((mt_pos hcr_mid z).mp hz).2.2⟩)
      (fun z ⟨hzP, hz1, hz2⟩ => (mt_pos hcr_mid z).mpr
        ⟨by
          rw [show cross TR TL z = -(uR - uL) * cross (C s.castSucc) (C s.succ) z by
            simp only [TL, TR, lerp, cross, px_add, py_add, px_smul, py_smul]; ring]
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (hC_supp s z hzP), hz1, hz2⟩)
  have hLmid' := hLmid.cg_s hmid_set
  let mL : ℕ := s.1 + 1
  obtain ⟨LL, hLL1, hLL2, hLL⟩ := arch_lh hr hP_conv hP_y hbase_mem C hC0
    (fun j => subset_convexHull ℝ _ ⟨j, rfl⟩) hCx hCy_pos hCy_nn hCy_hi hC_supp s hΔx_ge
    hxM_lo hr_xM hxM1 huL0 (by linarith) hTL_y_pos hTL_xm
  let mR : ℕ := k - s.1
  obtain ⟨LR, hLR1, hLR2, hLR⟩ := arch_rh hr hP_conv hP_y hbase_mem C hCk
    (fun j => subset_convexHull ℝ _ ⟨j, rfl⟩) hCx hCy_pos hCy_nn hCy_hi hC_supp s hΔx_ge
    hxM_hi hr_xM' (lt_of_lt_of_le hr hr_xM) (by linarith) huR1 hTR_y_pos hTR_xm
  have hall := arch_glue hP_y hTL_y_pos hTR_y_pos hTL_x_lt hTR_x_gt hLL hLmid' hLR
  refine ⟨_, by simp only [List.length_append]; omega, ?_, hall⟩
  simp only [List.length_append, Nat.cast_add]
  have hmid_r : (Lmid.length : ℝ) ≤ 2 := by exact_mod_cast hLm2
  have hx_sum : px TL + (1 - px TR) ≤ 1 := by linarith
  have hm_sum : (mL : ℝ) + (mR : ℝ) = (k : ℝ) + 1 := by
    exact_mod_cast (show mL + mR = k + 1 by dsimp [mL, mR]; have := s.2; omega)
  have hdx_sum : 2 * px TL / r + 2 * (1 - px TR) / r ≤ 5 * (n : ℝ) := calc
    2 * px TL / r + 2 * (1 - px TR) / r = 2 * (px TL + (1 - px TR)) / r := by ring
    _ ≤ 2 * 1 / r := by gcongr
    _ = 5 * (n : ℝ) := by dsimp [r]; field_simp
  linarith
private lemma thin_bd {n : ℕ} (hn : 3 ≤ n) {v : Fin n → Plane} (hv : iCW v)
    (hdiam : Metric.diam (convexHull ℝ (Set.range v)) = 1)
    (hu0 : pt 0 0 ∈ Set.range v) (hu1 : pt 1 0 ∈ Set.range v)
    (hthin : ∀ i : Fin n, |py (v i)| ≤ 1 / (5 * (n : ℝ))) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 64 * n ∧
      HasEquidiameterTriangulation (convexHull ℝ (Set.range v)) m := by
  obtain ⟨i0, hi0⟩ := hu0
  let w (t : Fin n) : Plane := v ⟨(t.1 + i0.1) % n, Nat.mod_lt _ (by omega)⟩
  have hw : iCW w := cw_r hn hv i0.1
  have hrange : Set.range w = Set.range v := by
    ext z; simp only [w, Set.mem_range]
    refine ⟨fun ⟨t, ht⟩ => ⟨_, ht⟩, fun ⟨j, hj⟩ =>
      ⟨⟨(j.1 + n - i0.1) % n, Nat.mod_lt _ (by omega)⟩, ?_⟩⟩
    rw [← hj]; congr 1; apply Fin.ext; dsimp
    rw [Nat.mod_add_mod, show j.1 + n - i0.1 + i0.1 = j.1 + n by have := i0.2; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  rw [← hrange] at hdiam hu1 ⊢
  have hw0 : w ⟨0, by omega⟩ = pt 0 0 := by
    dsimp [w]; rw [← hi0]; congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt i0.2])
  obtain ⟨i1, hi1⟩ := hu1
  have hi1_pos : 0 < i1.1 := by
    by_contra h
    have heq : i1 = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq, hw0] at hi1
    have := congrArg px hi1; simp [px_pt] at this
  let P := convexHull ℝ (Set.range w)
  have hbdd : Bornology.IsBounded P := by
    rw [show P = convexHull ℝ ((Finset.univ.image w : Finset Plane) : Set Plane) by simp [P]]
    exact bd_hl _
  have hw_thin : ∀ t : Fin n, |py (w t)| ≤ 1 / (5 * (n : ℝ)) := fun _ => hthin _
  have hw_x_strict : ∀ t : Fin n, t ≠ ⟨0, by omega⟩ → t ≠ i1 →
      0 < px (w t) ∧ px (w t) < 1 := fun t ht0 ht1 => by
    have hd0 := hdiam ▸ Metric.dist_le_diam_of_mem hbdd (subset_convexHull ℝ _ ⟨t, rfl⟩)
      (subset_convexHull ℝ _ ⟨⟨0, by omega⟩, hw0⟩)
    have hd1 := hdiam ▸ Metric.dist_le_diam_of_mem hbdd (subset_convexHull ℝ _ ⟨t, rfl⟩)
      (subset_convexHull ℝ _ ⟨i1, hi1⟩)
    have hs0 : px (w t) ^ 2 + py (w t) ^ 2 ≤ 1 := by
      have : dist (w t) (pt 0 0) ^ 2 ≤ 1 := by
        simpa using (sq_le_sq₀ dist_nonneg zero_le_one).mpr hd0
      rw [dsq_eq] at this; simpa [px_pt, py_pt] using this
    have hs1 : (px (w t) - 1) ^ 2 + py (w t) ^ 2 ≤ 1 := by
      have : dist (w t) (pt 1 0) ^ 2 ≤ 1 := by
        simpa using (sq_le_sq₀ dist_nonneg zero_le_one).mpr hd1
      rw [dsq_eq] at this; simpa [px_pt, py_pt] using this
    refine ⟨lt_of_le_of_ne (by linarith [sq_nonneg (px (w t)), sq_nonneg (py (w t))]) fun e => ?_,
      lt_of_le_of_ne (by linarith [sq_nonneg (px (w t) - 1), sq_nonneg (py (w t))]) fun e => ?_⟩
    · have hy0 : py (w t) = 0 := by norm_num [← e] at hs1; exact hs1
      exact ht0 (cw_ij hn hw (pt_ext (by simp [hw0, px_pt, ← e]) (by simp [hw0, py_pt, hy0])))
    · have hy0 : py (w t) = 0 := by norm_num [e] at hs0; exact hs0
      exact ht1 (cw_ij hn hw (pt_ext (by simp [hi1, px_pt, e]) (by simp [hi1, py_pt, hy0])))
  have harch_x : ∀ (k : ℕ) (C : Fin (k + 1) → Plane),
      C 0 = pt 0 0 → C (Fin.last k) = pt 1 0 →
      (∀ j : Fin (k + 1), 0 < j.1 → j.1 < k → 0 < px (C j) ∧ px (C j) < 1 ∧ 0 < py (C j)) →
      (∀ a b c : Fin (k + 1), a < b → b < c → cross (C a) (C b) (C c) < 0) →
      ∀ j : Fin k, px (C j.castSucc) < px (C j.succ) := by
    intro k C hc0 hck hmid hcw j
    by_cases hj0 : j.1 = 0
    · rw [show j.castSucc = 0 from Fin.ext hj0, hc0, px_pt]
      by_cases hjk : j.1 + 1 = k
      · rw [show j.succ = Fin.last k from Fin.ext hjk, hck, px_pt]; norm_num
      · exact (hmid j.succ (by dsimp; omega) (by dsimp; omega)).1
    · by_cases hjk : j.1 + 1 = k
      · rw [show j.succ = Fin.last k from Fin.ext hjk, hck, px_pt]
        exact (hmid j.castSucc (by dsimp; omega) (by dsimp; omega)).2.1
      · obtain ⟨hx1, hx1', hy1⟩ := hmid j.castSucc (by dsimp; omega) (by dsimp; omega)
        obtain ⟨hx2, _, hy2⟩ := hmid j.succ (by dsimp; omega) (by dsimp; omega)
        have c1 := hcw 0 j.castSucc j.succ (show 0 < j.1 by omega) (Nat.lt_succ_self j.1)
        have c2 := hcw j.castSucc j.succ (Fin.last k) (Nat.lt_succ_self j.1)
          (show j.1 + 1 < k by omega)
        rw [hc0] at c1; rw [hck] at c2; unfold cross at c1 c2; simp only [px_pt, py_pt] at c1 c2
        by_contra hle
        have hge : px (C j.succ) ≤ px (C j.castSucc) := not_lt.mp hle
        have hy_gt : py (C j.succ) < py (C j.castSucc) := lt_of_not_ge fun h => by
          linarith [mul_le_mul_of_nonneg_right hge hy1.le, mul_le_mul_of_nonneg_left h hx1.le]
        linarith [mul_nonneg (show 0 ≤ px (C j.castSucc) - px (C j.succ) by linarith) hy1.le,
          mul_pos (show 0 < py (C j.castSucc) - py (C j.succ) by linarith)
            (show 0 < 1 - px (C j.castSucc) by linarith)]
  have hpy_lo : ∀ t : Fin n, 0 < t.1 → t.1 < i1.1 → py (w t) < 0 := fun t h1 h2 => by
    have := hw ⟨0, by omega⟩ t i1 h1 h2
    rw [hw0, hi1] at this; unfold cross at this; simp only [px_pt, py_pt] at this; linarith
  have hpy_hi : ∀ t : Fin n, i1.1 < t.1 → 0 < py (w t) := fun t h1 => by
    have := hw ⟨0, by omega⟩ i1 t hi1_pos h1
    rw [hw0, hi1] at this; unfold cross at this; simp only [px_pt, py_pt] at this; linarith
  let r : ℝ := 2 / (5 * (n : ℝ))
  have hrhalf : r / 2 = 1 / (5 * (n : ℝ)) := by dsimp [r]; ring
  let kL : ℕ := i1.1
  let CL (j : Fin (kL + 1)) : Plane := refY (w ⟨j.1, by have := i1.2; omega⟩)
  let kU : ℕ := n - i1.1
  let CU (j : Fin (kU + 1)) : Plane := w ⟨(n - j.1) % n, Nat.mod_lt _ (by omega)⟩
  have hpy_refY : ∀ p, py (refY p) = -py p := fun _ => rfl
  have hpx_refY : ∀ p, px (refY p) = px p := fun _ => rfl
  have hCL_zip : 2 ≤ kL →
      ∃ L : List (Plane × Plane × Plane),
        1 ≤ L.length ∧
        (L.length : ℝ) ≤ 4 * (5 * (n : ℝ) + 2 * (kL : ℝ) + 2) + 2 ∧
        TriCut (convexHull ℝ (Set.range fun j : Fin (kL + 1) =>
          w ⟨j.1, by have := i1.2; omega⟩)) r L := fun hkL2 => by
    have h0 : CL 0 = pt 0 0 := by
      dsimp [CL]; rw [hw0]; apply pt_ext <;> simp [hpx_refY, hpy_refY, px_pt, py_pt]
    have hk : CL (Fin.last kL) = pt 1 0 := by
      dsimp [CL, Fin.last, kL]; rw [hi1]
      apply pt_ext <;> simp [hpx_refY, hpy_refY, px_pt, py_pt]
    have hcw : ∀ a b c : Fin (kL + 1), a < b → b < c → cross (CL a) (CL b) (CL c) < 0 := by
      intro a b c hab hbc; dsimp [CL]; rw [cross_refY]
      linarith [hw ⟨a.1, by have := i1.2; omega⟩ ⟨b.1, by have := i1.2; omega⟩
        ⟨c.1, by have := i1.2; omega⟩ hab hbc]
    have hmid : ∀ j : Fin (kL + 1), 0 < j.1 → j.1 < kL →
        0 < px (CL j) ∧ px (CL j) < 1 ∧ 0 < py (CL j) := fun j h1 h2 => by
      obtain ⟨hx1, hx2⟩ := hw_x_strict ⟨j.1, by have := i1.2; omega⟩
        (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
        (fun e => by have := congrArg Fin.val e; dsimp [kL] at *; omega)
      refine ⟨hx1, hx2, ?_⟩
      dsimp [CL]; rw [hpy_refY]; linarith [hpy_lo ⟨j.1, by have := i1.2; omega⟩ h1 h2]
    obtain ⟨L₀, hL1, hL2, hL₀⟩ := arch_zip hn hkL2 i1.2 CL h0 hk
      (harch_x kL CL h0 hk hmid hcw) (fun j h1 h2 => (hmid j h1 h2).2.2)
      (fun j => by
        dsimp [CL]; rw [hpy_refY, hrhalf]
        exact (neg_le_abs _).trans (hw_thin _)) hcw
    have himg : convexHull ℝ (Set.range CL) =
        refY '' convexHull ℝ (Set.range fun j : Fin (kL + 1) =>
          w ⟨j.1, by have := i1.2; omega⟩) := by
      rw [← AffineEquiv.coe_toAffineMap, (refY.toAffineMap).image_convexHull]
      congr 1; ext z; simp [CL, AffineEquiv.coe_toAffineMap]
    rw [himg] at hL₀
    exact ⟨_, by simpa using hL1, by simpa using hL2, hL₀.map_isometry refY dist_refY⟩
  have hCU_last : CU (Fin.last kU) = pt 1 0 := by
    dsimp [CU, Fin.last, kU]; rw [← hi1]; congr 1; apply Fin.ext
    simp only [show n - (n - i1.1) = i1.1 by have := i1.2; omega, Nat.mod_eq_of_lt i1.2]
  have hCU_zip : 2 ≤ kU →
      ∃ L : List (Plane × Plane × Plane),
        1 ≤ L.length ∧
        (L.length : ℝ) ≤ 4 * (5 * (n : ℝ) + 2 * (kU : ℝ) + 2) + 2 ∧
        TriCut (convexHull ℝ (Set.range CU)) r L := fun hkU2 => by
    have h0 : CU 0 = pt 0 0 := by simp [CU, hw0]
    have hidx : ∀ j : Fin (kU + 1), 0 < j.1 → (n - j.1) % n = n - j.1 := fun j hj =>
      Nat.mod_eq_of_lt (by omega)
    have hcw : ∀ a b c : Fin (kU + 1), a < b → b < c → cross (CU a) (CU b) (CU c) < 0 := by
      intro a b c hab hbc; change a.1 < b.1 at hab; change b.1 < c.1 at hbc; dsimp [CU]
      by_cases ha0 : a.1 = 0
      · simp only [ha0, Nat.sub_zero, Nat.mod_self, hidx b (by omega), hidx c (by omega)]
        rw [cs12]
        linarith [hw ⟨0, by omega⟩ ⟨n - c.1, by omega⟩ ⟨n - b.1, by omega⟩
          (Fin.mk_lt_mk.mpr (by have := c.2; dsimp [kU] at *; omega))
          (Fin.mk_lt_mk.mpr (by have := c.2; dsimp [kU] at *; omega))]
      · simp only [hidx a (by omega), hidx b (by omega), hidx c (by omega)]
        have h1 := hw ⟨n - c.1, by omega⟩ ⟨n - b.1, by omega⟩ ⟨n - a.1, by omega⟩
          (Fin.mk_lt_mk.mpr (by have := c.2; dsimp [kU] at *; omega))
          (Fin.mk_lt_mk.mpr (by have := b.2; dsimp [kU] at *; omega))
        have h2 : cross (w ⟨n - a.1, by omega⟩) (w ⟨n - b.1, by omega⟩) (w ⟨n - c.1, by omega⟩) =
            -cross (w ⟨n - c.1, by omega⟩) (w ⟨n - b.1, by omega⟩) (w ⟨n - a.1, by omega⟩) := by
          unfold cross; ring
        linarith
    have hmid : ∀ j : Fin (kU + 1), 0 < j.1 → j.1 < kU →
        0 < px (CU j) ∧ px (CU j) < 1 ∧ 0 < py (CU j) := fun j h1 h2 => by
      rw [show CU j = w ⟨n - j.1, by omega⟩ from congrArg w (Fin.ext (hidx j h1))]
      obtain ⟨hx1, hx2⟩ := hw_x_strict ⟨n - j.1, by omega⟩
        (fun e => by have := congrArg Fin.val e; dsimp [kU] at *; omega)
        (fun e => by have := congrArg Fin.val e; dsimp [kU] at *; omega)
      exact ⟨hx1, hx2, hpy_hi _ (Fin.mk_lt_mk.mpr (by dsimp [kU] at h2; omega))⟩
    exact arch_zip hn hkU2 (by dsimp [kU]; omega) CU h0 hCU_last
      (harch_x kU CU h0 hCU_last hmid hcw) (fun j h1 h2 => (hmid j h1 h2).2.2)
      (fun j => by rw [hrhalf]; exact (le_abs_self _).trans (hw_thin _)) hcw
  have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hi1_one : i1.1 = 1
  · obtain ⟨LU, h1, h2, hLU⟩ := hCU_zip (by dsimp [kU]; omega)
    have hset : Set.range CU = Set.range w := by
      ext z; simp only [CU, Set.mem_range]
      refine ⟨fun ⟨_, hj⟩ => ⟨_, hj⟩, fun ⟨t, ht⟩ => ?_⟩
      by_cases ht0 : t.1 = 0
      · exact ⟨0, by rw [← ht]; congr 1; exact Fin.ext (by simp [ht0])⟩
      · refine ⟨⟨n - t.1, by dsimp [kU]; omega⟩, ?_⟩
        rw [← ht]; congr 1; apply Fin.ext; dsimp
        rw [show n - (n - t.1) = t.1 by have := t.2; omega, Nat.mod_eq_of_lt t.2]
    rw [hset] at hLU
    have hkUr : (kU : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show kU ≤ n by dsimp [kU]; omega)
    exact ⟨LU.length, h1, by exact_mod_cast (show (LU.length : ℝ) ≤ (64 * n : ℕ) by
      push_cast; linarith), od_has hLU.toHasOfDiam⟩
  · by_cases hi1_last : i1.1 = n - 1
    · obtain ⟨LL, h1, h2, hLL⟩ := hCL_zip (by dsimp [kL]; omega)
      have hset : (Set.range fun j : Fin (kL + 1) => w ⟨j.1, by have := i1.2; omega⟩) =
          Set.range w := by
        ext z; simp only [Set.mem_range]
        exact ⟨fun ⟨_, hj⟩ => ⟨_, hj⟩, fun ⟨t, ht⟩ => ⟨⟨t.1, by dsimp [kL]; omega⟩, ht⟩⟩
      rw [hset] at hLL
      have hkLr : (kL : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show kL ≤ n by dsimp [kL]; omega)
      exact ⟨LL.length, h1, by exact_mod_cast (show (LL.length : ℝ) ≤ (64 * n : ℕ) by
        push_cast; linarith), od_has hLL.toHasOfDiam⟩
    · obtain ⟨LL, hL1, hL2, hLL⟩ := hCL_zip (by dsimp [kL]; omega)
      obtain ⟨LU, hU1, hU2, hLU⟩ := hCU_zip (by dsimp [kU]; have := i1.2; omega)
      let PL := convexHull ℝ (Set.range fun j : Fin (kL + 1) => w ⟨j.1, by have := i1.2; omega⟩)
      let PU := convexHull ℝ (Set.range CU)
      have hPL_y : ∀ z ∈ PL, py z ≤ 0 := convexHull_min
        (by
          rintro _ ⟨j, rfl⟩
          change py (w ⟨j.1, _⟩) ≤ 0
          by_cases hj0 : j.1 = 0
          · rw [show w ⟨j.1, _⟩ = w ⟨0, by omega⟩ from congrArg w (Fin.ext hj0), hw0, py_pt]
          · by_cases hjk : j.1 = kL
            · rw [show w ⟨j.1, _⟩ = w i1 from congrArg w (Fin.ext hjk), hi1, py_pt]
            · exact (hpy_lo ⟨j.1, by have := j.2; dsimp [kL] at *; omega⟩
                (Nat.pos_of_ne_zero hj0)
                (Fin.mk_lt_mk.mpr (by have := j.2; dsimp [kL] at *; omega))).le)
        (fun _ hx _ hy _ _ ha hb _ =>
          add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx)
            (mul_nonpos_of_nonneg_of_nonpos hb hy))
      have hPU_y : ∀ z ∈ PU, 0 ≤ py z := convexHull_min
        (by
          rintro _ ⟨j, rfl⟩
          by_cases hj0 : j.1 = 0
          · have : CU j = pt 0 0 := by simp [CU, hj0, hw0]
            exact (this ▸ py_pt 0 0).symm.le
          · by_cases hjk : j.1 = kU
            · have : CU j = pt 1 0 := hCU_last ▸ congrArg CU (Fin.ext hjk)
              exact (this ▸ py_pt 1 0).symm.le
            · dsimp [CU]
              rw [show (⟨(n - j.1) % n, _⟩ : Fin n) = ⟨n - j.1, by omega⟩ from
                Fin.ext (Nat.mod_eq_of_lt (by omega))]
              exact (hpy_hi _ (by dsimp [kU] at *; omega)).le)
        (fun _ hx _ hy _ _ ha hb _ => add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))
      have hdisj : Disjoint (interior PL) (interior PU) := by
        refine Set.disjoint_left.mpr fun z hz1 hz2 => ?_
        have hy0 : py z = 0 :=
          le_antisymm (hPL_y z (interior_subset hz1)) (hPU_y z (interior_subset hz2))
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz1
        let q := pt (px z) (ε / 2)
        have hdist : dist q z < ε := by
          have hsq : dist q z ^ 2 = (ε / 2) ^ 2 := by rw [dsq_eq]; simp [q, px_pt, py_pt, hy0]
          have : dist q z = ε / 2 := (sq_eq_sq₀ dist_nonneg (half_pos hε).le).mp hsq
          linarith
        have := hPL_y q (interior_subset (hball hdist)); simp [q, py_pt] at this; linarith
      have hunion : PL ∪ PU = P := by
        refine Set.Subset.antisymm ?_ (convexHull_min ?_ ?_)
        · rintro z (hz | hz) <;>
            exact convexHull_mono (by rintro _ ⟨_, rfl⟩; exact ⟨_, rfl⟩) hz
        · rintro _ ⟨t, rfl⟩
          by_cases ht : t.1 ≤ i1.1
          · exact Or.inl (subset_convexHull ℝ _ ⟨⟨t.1, by dsimp [kL]; omega⟩, rfl⟩)
          · refine Or.inr (subset_convexHull ℝ _ ⟨⟨n - t.1, by dsimp [kU]; omega⟩, ?_⟩)
            dsimp [CU]; congr 1; apply Fin.ext; dsimp
            rw [show n - (n - t.1) = t.1 by have := t.2; omega, Nat.mod_eq_of_lt t.2]
        · have hseg_both : ∀ q ∈ P, py q = 0 → q ∈ PL ∧ q ∈ PU := fun q hqP hqy => by
            have hd0 := hdiam ▸ Metric.dist_le_diam_of_mem hbdd hqP
              (subset_convexHull ℝ _ ⟨⟨0, by omega⟩, hw0⟩)
            have hd1 := hdiam ▸ Metric.dist_le_diam_of_mem hbdd hqP
              (subset_convexHull ℝ _ ⟨i1, hi1⟩)
            have hx0 : 0 ≤ px q := by
              have h := (sq_le_sq₀ dist_nonneg zero_le_one).mpr hd1
              rw [dsq_eq] at h; simp only [px_pt, py_pt, hqy, sub_zero] at h
              linarith [(abs_le_of_sq_le_sq' (by linarith : (px q - 1) ^ 2 ≤ 1 ^ 2) zero_le_one).1]
            have hx1 : px q ≤ 1 := by
              have h := (sq_le_sq₀ dist_nonneg zero_le_one).mpr hd0
              rw [dsq_eq] at h; simp only [px_pt, py_pt, hqy, sub_zero] at h
              exact (abs_le_of_sq_le_sq' (by linarith : px q ^ 2 ≤ 1 ^ 2) zero_le_one).2
            have hqeq : (1 - px q) • pt 0 0 + px q • pt 1 0 = q := by
              apply pt_ext <;> simp [px_pt, py_pt, px_add, py_add, px_smul, py_smul, hqy]
            have hL0 : pt 0 0 ∈ PL := subset_convexHull ℝ _ ⟨0, hw0⟩
            have hL1 : pt 1 0 ∈ PL := subset_convexHull ℝ _ ⟨Fin.last kL, hi1⟩
            have hU0 : pt 0 0 ∈ PU := subset_convexHull ℝ _ ⟨0, by simp [CU, hw0]⟩
            have hU1 : pt 1 0 ∈ PU := subset_convexHull ℝ _ ⟨Fin.last kU, hCU_last⟩
            exact ⟨hqeq ▸ (convex_convexHull ℝ _) hL0 hL1 (by linarith) hx0 (by ring),
              hqeq ▸ (convex_convexHull ℝ _) hU0 hU1 (by linarith) hx0 (by ring)⟩
          have hcross : ∀ x ∈ PL, ∀ y ∈ PU, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
              a • x + b • y ∈ PL ∪ PU := fun x hx y hy a b ha hb hab => by
            have hxP : x ∈ P := convexHull_mono (by rintro _ ⟨_, rfl⟩; exact ⟨_, rfl⟩) hx
            have hyP : y ∈ P := convexHull_mono (by rintro _ ⟨_, rfl⟩; exact ⟨_, rfl⟩) hy
            have hyx := hPL_y x hx; have hyy := hPU_y y hy
            by_cases hdy : py y - py x = 0
            · exact Or.inr ((convex_convexHull ℝ _) (hseg_both x hxP (by linarith)).2 hy ha hb hab)
            · have hdy_pos : 0 < py y - py x :=
                lt_of_le_of_ne (by linarith) (Ne.symm hdy)
              let t0 : ℝ := (-py x) / (py y - py x)
              have ht0_0 : 0 ≤ t0 := div_nonneg (by linarith) hdy_pos.le
              have ht0_1 : t0 ≤ 1 := (div_le_one hdy_pos).mpr (by linarith)
              let q : Plane := (1 - t0) • x + t0 • y
              have hqP : q ∈ P := (convex_convexHull ℝ _) hxP hyP (by linarith) ht0_0 (by ring)
              have hqy : py q = 0 := by
                simp only [q, py_add, py_smul, t0]; have := hdy_pos.ne'; field_simp; ring
              obtain ⟨hqL, hqU⟩ := hseg_both q hqP hqy
              rcases le_total b t0 with hbt | hbt
              · by_cases ht0z : t0 = 0
                · have hb0 : b = 0 := le_antisymm (ht0z ▸ hbt) hb
                  rw [hb0, show a = 1 by linarith]; simpa using Or.inl hx
                · have ht0p : 0 < t0 := lt_of_le_of_ne ht0_0 (Ne.symm ht0z)
                  rw [show a • x + b • y = (1 - b / t0) • x + (b / t0) • q by
                    rw [show a = 1 - b by linarith]; have := ht0p.ne'; dsimp [q]
                    apply pt_ext <;> simp only [px_add, py_add, px_smul, py_smul] <;>
                      field_simp <;> ring]
                  exact Or.inl ((convex_convexHull ℝ _) hx hqL
                    (sub_nonneg.mpr ((div_le_one ht0p).mpr hbt))
                    (div_nonneg hb ht0p.le) (by ring))
              · by_cases ht01 : t0 = 1
                · have hb1 : b = 1 := le_antisymm (by linarith) (ht01 ▸ hbt)
                  rw [hb1, show a = 0 by linarith]; simpa using Or.inr hy
                · have h1t0 : 0 < 1 - t0 := sub_pos.mpr (lt_of_le_of_ne ht0_1 ht01)
                  rw [show a • x + b • y = (a / (1 - t0)) • q + (1 - a / (1 - t0)) • y by
                    rw [show b = 1 - a by linarith]; have := h1t0.ne'; dsimp [q]
                    apply pt_ext <;> simp only [px_add, py_add, px_smul, py_smul] <;>
                      field_simp <;> ring]
                  have hale : a / (1 - t0) ≤ 1 := (div_le_one h1t0).mpr (by linarith)
                  exact Or.inr ((convex_convexHull ℝ _) hqU hy
                    (div_nonneg ha h1t0.le) (by linarith) (by ring))
          intro x hx y hy a b ha hb hab
          rcases hx with hx | hx <;> rcases hy with hy | hy
          · exact Or.inl ((convex_convexHull ℝ _) hx hy ha hb hab)
          · exact hcross x hx y hy a b ha hb hab
          · rw [add_comm]; exact hcross y hy x hx b a hb ha (add_comm a b ▸ hab)
          · exact Or.inr ((convex_convexHull ℝ _) hx hy ha hb hab)
      have hall := (hLL.append hLU hdisj).cg_s hunion
      have hk_sum : (kL : ℝ) + (kU : ℝ) = (n : ℝ) := by
        exact_mod_cast (show kL + kU = n by dsimp [kL, kU]; have := i1.2; omega)
      have hle : (LL ++ LU).length ≤ 64 * n := by
        exact_mod_cast (show ((LL ++ LU).length : ℝ) ≤ (64 * n : ℕ) by
          rw [List.length_append, Nat.cast_add]; push_cast; linarith)
      exact ⟨(LL ++ LU).length, by simp only [List.length_append]; omega, hle,
        od_has hall.toHasOfDiam⟩
private lemma vq_hl {V W : Finset Plane}
    (hstr : ∀ x ∈ V, x ∉ convexHull ℝ (V.erase x : Set Plane)) (hcard : V.card = W.card)
    (heq : convexHull ℝ (V : Set Plane) = convexHull ℝ (W : Set Plane)) :
    V = W := by
  refine Finset.eq_of_subset_of_card_le (fun x hxV => ?_) hcard.ge
  by_contra hnot
  have hmem : x ∈ convexHull ℝ (W : Set Plane) := heq ▸ subset_convexHull ℝ _ hxV
  rw [Finset.convexHull_eq] at hmem
  obtain ⟨wt, hwt0, hwt1, hcm⟩ := hmem; rw [Finset.centerMass_eq_of_sum_1 _ _ hwt1] at hcm
  have hz_in : ∀ z : W, ∃ g : Plane → ℝ,
      (∀ y ∈ V, 0 ≤ g y) ∧ ∑ y ∈ V, g y = 1 ∧ ∑ y ∈ V, g y • y = z.1 := fun z => by
    have : z.1 ∈ convexHull ℝ (V : Set Plane) := heq.symm ▸ subset_convexHull ℝ _ z.2
    rw [Finset.convexHull_eq] at this
    obtain ⟨g, hg0, hg1, hgcm⟩ := this
    rw [Finset.centerMass_eq_of_sum_1 _ _ hg1] at hgcm; exact ⟨g, hg0, hg1, hgcm⟩
  choose g hg0 hg1 hgsum using hz_in
  let α (y : Plane) : ℝ := ∑ z : W, wt z.1 * g z y
  have hα0 : ∀ y ∈ V, 0 ≤ α y := fun y hy =>
    Finset.sum_nonneg fun z _ => mul_nonneg (hwt0 z.1 z.2) (hg0 z y hy)
  have hwt_s : ∑ z : W, wt z.1 = 1 := (Finset.sum_attach W wt).trans hwt1
  have hα1 : ∑ y ∈ V, α y = 1 := by
    dsimp [α]; rw [Finset.sum_comm]
    calc ∑ z : W, ∑ y ∈ V, wt z.1 * g z y
        = ∑ z : W, wt z.1 * ∑ y ∈ V, g z y :=
          Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
      _ = 1 := by simp only [hg1, mul_one]; exact hwt_s
  have hα_pt : ∑ y ∈ V, α y • y = x := by
    dsimp [α]
    calc ∑ y ∈ V, (∑ z : W, wt z.1 * g z y) • y
        = ∑ y ∈ V, ∑ z : W, (wt z.1 * g z y) • y := Finset.sum_congr rfl fun _ _ => Finset.sum_smul
      _ = ∑ z : W, wt z.1 • ∑ y ∈ V, g z y • y := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun y _ => mul_smul (wt z.1) (g z y) y
      _ = ∑ z ∈ W, wt z • z := by simp [hgsum, Finset.sum_attach W fun z => wt z • z]
      _ = x := hcm
  have hgx1 : ∀ z : W, g z x ≤ 1 := fun z =>
    hg1 z ▸ Finset.single_le_sum (fun y hy => hg0 z y hy) hxV
  have hαx_lt : α x < 1 := by
    refine lt_of_le_of_ne
      (hwt_s ▸ Finset.sum_le_sum fun z _ => mul_le_of_le_one_right (hwt0 z.1 z.2) (hgx1 z))
      fun h1 => ?_
    obtain ⟨z₀, hz₀⟩ : ∃ z : W, 0 < wt z.1 := by
      by_contra hall
      have : ∀ z : W, wt z.1 = 0 := fun z =>
        le_antisymm (not_lt.mp fun h => hall ⟨z, h⟩) (hwt0 z.1 z.2)
      simp only [this, Finset.sum_const_zero] at hwt_s; norm_num at hwt_s
    have hdiff : ∑ z : W, wt z.1 * (1 - g z x) = 0 := by
      have : ∑ z : W, wt z.1 * (1 - g z x) = (∑ z : W, wt z.1) - α x := by
        dsimp [α]; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      linarith
    have hz0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ =>
      mul_nonneg (hwt0 z.1 z.2) (sub_nonneg.mpr (hgx1 z))).mp hdiff z₀ (Finset.mem_univ z₀)
    have hgx_eq : g z₀ x = 1 := by linarith [(mul_eq_zero.mp hz0).resolve_left hz₀.ne']
    have hoth : ∀ y ∈ V.erase x, g z₀ y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y hy =>
        hg0 z₀ y (Finset.mem_of_mem_erase hy)).mp
        (by linarith [Finset.add_sum_erase V (g z₀) hxV, hg1 z₀])
    have heqz : z₀.1 = x := by
      rw [← hgsum z₀, ← Finset.add_sum_erase V (fun y => g z₀ y • y) hxV, hgx_eq, one_smul,
        Finset.sum_eq_zero fun y hy => by rw [hoth y hy, zero_smul], add_zero]
    exact hnot (heqz ▸ z₀.2)
  have h1α : 0 < 1 - α x := by linarith
  refine hstr x hxV ?_
  rw [Finset.convexHull_eq]
  let α' (y : Plane) : ℝ := α y / (1 - α x)
  have hα'1 : ∑ y ∈ V.erase x, α' y = 1 := by
    dsimp [α']; rw [← Finset.sum_div]
    have := Finset.add_sum_erase V α hxV; have := h1α.ne'; field_simp; linarith
  refine ⟨α', fun y hy => div_nonneg (hα0 y (Finset.mem_of_mem_erase hy)) h1α.le, hα'1, ?_⟩
  rw [Finset.centerMass_eq_of_sum_1 _ _ hα'1]
  have hpt2 := (Finset.add_sum_erase V (fun y => α y • y) hxV).trans hα_pt
  have her : ∑ y ∈ V.erase x, α y • y = (1 - α x) • x := by
    calc ∑ y ∈ V.erase x, α y • y
        = (α x • x + ∑ y ∈ V.erase x, α y • y) - α x • x := by module
      _ = (1 - α x) • x := by rw [hpt2]; module
  calc ∑ y ∈ V.erase x, α' y • y
      = (1 / (1 - α x)) • ∑ y ∈ V.erase x, α y • y := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ => by dsimp [α']; rw [div_eq_inv_mul, one_div, mul_smul]
    _ = x := by rw [her, smul_smul, one_div_mul_cancel h1α.ne', one_smul]
private lemma nm_ng {n : ℕ} (hn : 3 ≤ n) {P : Set Plane} (hP : IsConvexNGon n P) :
    ∃ (Φ : Plane ≃ᵃ[ℝ] Plane) (D : ℝ) (v : Fin n → Plane),
      0 < D ∧ D = Metric.diam P ∧
      (∀ p q, dist (Φ p) (Φ q) = dist p q / D) ∧
      iCW v ∧
      Φ '' P = convexHull ℝ (Set.range v) ∧
      Metric.diam (convexHull ℝ (Set.range v)) = 1 ∧
      pt 0 0 ∈ Set.range v ∧ pt 1 0 ∈ Set.range v := by
  obtain ⟨V, hcard, hstr, hPeq⟩ := hP
  obtain ⟨u, huV, w, hwV, hdiam⟩ := dm_h (V := V) (Finset.card_pos.mp (by omega))
  rw [← hPeq] at hdiam
  have huw : u ≠ w := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < V.card by omega)
    have hpos : 0 < Metric.diam P := lt_of_lt_of_le (dist_pos.mpr hab)
      (hPeq ▸ Metric.dist_le_diam_of_mem (bd_hl V)
        (subset_convexHull ℝ _ ha) (subset_convexHull ℝ _ hb))
    exact dist_pos.mp (hdiam ▸ hpos)
  obtain ⟨Φ, hD, hdist, hΦu, hΦw⟩ := ex_su huw
  obtain ⟨v, hv, hveq⟩ := cw_ng hn (ngon_img Φ ⟨V, hcard, hstr, hPeq⟩)
  have hfeq : V.image Φ = Finset.univ.image v := by
    refine vq_hl ?_ ?_ ?_
    · intro q hq hmem
      obtain ⟨x, hxV, rfl⟩ := Finset.mem_image.mp hq
      refine hstr x hxV ?_
      have h1 : Φ.symm.toAffineMap (Φ x) ∈ (Φ.symm.toAffineMap : Plane → Plane) ''
          convexHull ℝ ((V.image Φ).erase (Φ x) : Set Plane) := ⟨Φ x, hmem, rfl⟩
      rw [Φ.symm.toAffineMap.image_convexHull] at h1
      have this : x ∈ convexHull ℝ ((Φ.symm.toAffineMap : Plane → Plane) ''
          ((V.image Φ).erase (Φ x) : Set Plane)) := by
        simpa [AffineEquiv.coe_toAffineMap] using h1
      refine convexHull_mono ?_ this
      rintro _ ⟨_, hy, rfl⟩
      obtain ⟨hyne, hyV⟩ := Finset.mem_erase.mp hy; obtain ⟨z, hzV, rfl⟩ := Finset.mem_image.mp hyV
      simp only [AffineEquiv.coe_toAffineMap, Φ.symm_apply_apply]
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun e => hyne (congrArg Φ e), hzV⟩)
    · rw [Finset.card_image_of_injective _ Φ.injective, hcard,
        Finset.card_image_of_injective _ (cw_ij hn hv), Finset.card_fin]
    · have himg : Φ '' P = convexHull ℝ ((V.image Φ : Finset Plane) : Set Plane) := by
        rw [hPeq, ← AffineEquiv.coe_toAffineMap, (Φ.toAffineMap).image_convexHull]
        congr 1; ext z; simp [AffineEquiv.coe_toAffineMap]
      rw [← himg, hveq]; simp
  have hrange_eq : Set.range v = Φ '' (V : Set Plane) := by
    have := congrArg (fun S : Finset Plane => (S : Set Plane)) hfeq.symm; simpa using this
  have hdiam1 : Metric.diam (convexHull ℝ (Set.range v)) = 1 := by
    rw [← hveq, diam_sim Φ (one_div_pos.mpr hD)
      (fun p q => by rw [hdist, div_eq_inv_mul, one_div]) P,
      hdiam, one_div_mul_cancel hD.ne']
  exact ⟨Φ, dist u w, v, hD, hdiam.symm, hdist, hv, hveq, hdiam1,
    hrange_eq.symm ▸ ⟨u, huV, hΦu⟩, hrange_eq.symm ▸ ⟨w, hwV, hΦw⟩⟩
private lemma unif_bd {n : ℕ} (hn : 3 ≤ n) {P : Set Plane}
    (hP : IsConvexNGon n P) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 704 * n ^ 3 ∧ HasEquidiameterTriangulation P m := by
  obtain ⟨Φ, D, v, hD, _, hdist, hv, hveq, hdiam1, hu0, hu1⟩ := nm_ng hn hP
  have hpull : ∀ m, HasEquidiameterTriangulation (convexHull ℝ (Set.range v)) m →
      HasEquidiameterTriangulation P m := fun m ⟨T, r, hr, hnd, hpw, hun, hdm⟩ =>
    od_has
      (pullback_sim Φ (one_div_pos.mpr hD)
        (fun p q => by rw [hdist, div_eq_inv_mul, one_div])
        ⟨hr, T, hnd, hpw, hun.trans hveq.symm, hdm⟩)
  by_cases hfat : ∃ iw : Fin n, 1 / (5 * (n : ℝ)) < |py (v iw)|
  · obtain ⟨iw, hiw⟩ := hfat
    obtain ⟨m, hm1, hm2, hm⟩ := fat_bd hn hv hdiam1 hu0 hu1 hiw
    exact ⟨m, hm1, hm2, hpull m hm⟩
  · obtain ⟨m, hm1, hm2, hm⟩ := thin_bd hn hv hdiam1 hu0 hu1
      (fun i => not_lt.mp fun h => hfat ⟨i, h⟩)
    exact ⟨m, hm1, le_trans hm2 (by nlinarith [show 1 ≤ n ^ 2 by nlinarith]), hpull m hm⟩
private lemma strip_bd {n : ℕ} (hn : 3 ≤ n) {P : Set Plane}
    (hP : IsConvexNGon n P) {u : Plane} (hu : ‖u‖ = 1) (hstrip : ∀ x ∈ P, ∀ y ∈ P,
      |@inner ℝ Plane _ u (x - y)| ≤ Metric.diam P / (10 * (n : ℝ))) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 64 * n ∧ HasEquidiameterTriangulation P m := by
  obtain ⟨Φ, D, v, hD, hD_eq, hdist, hv, hveq, hdiam1, hu0, hu1⟩ := nm_ng hn hP
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmem : ∀ q ∈ convexHull ℝ (Set.range v), Φ.symm q ∈ P := fun q hq => by
    rw [← hveq] at hq; obtain ⟨z, hz, rfl⟩ := hq; simpa using hz
  have hd_symm : ∀ a b : Plane, dist (Φ.symm a) (Φ.symm b) = D * dist a b := fun a b => by
    have := hdist (Φ.symm a) (Φ.symm b)
    rw [Φ.apply_symm_apply, Φ.apply_symm_apply, eq_div_iff hD.ne'] at this; linarith
  let p0 := Φ.symm (pt 0 0); let p1 := Φ.symm (pt 1 0)
  have hp0 : p0 ∈ P := hmem _ (subset_convexHull ℝ _ hu0)
  have hp1 : p1 ∈ P := hmem _ (subset_convexHull ℝ _ hu1); let e1 : Plane := (1 / D) • (p1 - p0)
  let e2 : Plane := (1 / D) • (Φ.symm (pt 0 1) - p0)
  have haff : ∀ q : Plane, Φ.symm q - p0 = (D * px q) • e1 + (D * py q) • e2 := fun q => by
    have hvadd : ∀ a : Plane, Φ.symm (a + pt 0 0) - p0 = Φ.symm.linear a := fun a => by
      have := Φ.symm.map_vadd (pt 0 0) a
      change Φ.symm (a + pt 0 0) = Φ.symm.linear a + p0 at this; rw [this]; abel
    have hq : q = (px q • pt 1 0 + py q • pt 0 1) + pt 0 0 := by
      apply pt_ext <;> simp [px_pt, py_pt, px_add, py_add, px_smul, py_smul]
    have h1 : Φ.symm.linear (pt 1 0) = D • e1 := by
      rw [← hvadd (pt 1 0), show pt 1 0 + pt 0 0 = pt 1 0 by apply pt_ext <;> simp [px_pt, py_pt,
        px_add, py_add]]
      dsimp [e1, p1]; rw [smul_smul, mul_one_div_cancel hD.ne', one_smul]
    have h2 : Φ.symm.linear (pt 0 1) = D • e2 := by
      rw [← hvadd (pt 0 1), show pt 0 1 + pt 0 0 = pt 0 1 by apply pt_ext <;> simp [px_pt, py_pt,
        px_add, py_add]]
      dsimp [e2]; rw [smul_smul, mul_one_div_cancel hD.ne', one_smul]
    conv_lhs => rw [hq]
    rw [hvadd, map_add, map_smul, map_smul, h1, h2]
    rw [smul_smul (px q) D e1, smul_smul (py q) D e2, mul_comm (px q) D, mul_comm (py q) D]
  have he1_n : px e1 ^ 2 + py e1 ^ 2 = 1 := by
    have : ‖e1‖ = 1 := by
      simp only [e1, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hD), ← dist_eq_norm,
        p1, p0, hd_symm, one_div_mul_eq_div, mul_div_cancel_left₀ _ hD.ne']
      have h1 : dist (pt 1 0) (pt 0 0) ^ 2 = 1 := by rw [dsq_eq]; simp [px_pt, py_pt]
      exact (sq_eq_one_iff.mp h1).resolve_right (by linarith [@dist_nonneg _ _ (pt 1 0) (pt 0 0)])
    rw [← nsq_eq, this, one_pow]
  have he2_n : px e2 ^ 2 + py e2 ^ 2 = 1 := by
    have : ‖e2‖ = 1 := by
      simp only [e2, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hD), ← dist_eq_norm,
        p0, hd_symm, one_div_mul_eq_div, mul_div_cancel_left₀ _ hD.ne']
      have h1 : dist (pt 0 1) (pt 0 0) ^ 2 = 1 := by rw [dsq_eq]; simp [px_pt, py_pt]
      exact (sq_eq_one_iff.mp h1).resolve_right (by linarith [@dist_nonneg _ _ (pt 0 1) (pt 0 0)])
    rw [← nsq_eq, this, one_pow]
  have he12 : px e1 * px e2 + py e1 * py e2 = 0 := by
    have hd12 : ‖e1 - e2‖ ^ 2 = 2 := by
      rw [show e1 - e2 = (1 / D) • (Φ.symm (pt 1 0) - Φ.symm (pt 0 1)) by
        simp only [e1, e2, p1, p0]; module,
        norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hD), ← dist_eq_norm, hd_symm,
        one_div_mul_eq_div, mul_div_cancel_left₀ _ hD.ne', dsq_eq]
      simp only [px_pt, py_pt]; norm_num
    rw [nsq_eq, px_sub, py_sub] at hd12; linarith
  have hdet : (px e1 * py e2 - py e1 * px e2) ^ 2 = 1 := by
    calc (px e1 * py e2 - py e1 * px e2) ^ 2
        = (px e1 ^ 2 + py e1 ^ 2) * (px e2 ^ 2 + py e2 ^ 2) -
          (px e1 * px e2 + py e1 * py e2) ^ 2 := by ring
      _ = 1 := by rw [he1_n, he2_n, he12]; ring
  have hy1_x2 : py e1 ^ 2 = px e2 ^ 2 := by
    have : py e1 ^ 2 - px e2 ^ 2 = 0 := by
      linear_combination px e2 ^ 2 * he1_n - py e1 ^ 2 * he2_n -
        (px e1 * px e2 - py e1 * py e2) * he12
    linarith
  have hc1 : px e1 ^ 2 + px e2 ^ 2 = 1 := by linarith
  have hc2 : py e1 ^ 2 + py e2 ^ 2 = 1 := by linarith
  have hc12 : px e1 * py e1 + px e2 * py e2 = 0 := by
    have : (px e1 * py e1 + px e2 * py e2) ^ 2 = 0 := by
      calc (px e1 * py e1 + px e2 * py e2) ^ 2
          = (px e1 ^ 2 + px e2 ^ 2) * (py e1 ^ 2 + py e2 ^ 2) -
            (px e1 * py e2 - py e1 * px e2) ^ 2 := by ring
        _ = 0 := by rw [hc1, hc2, hdet]; ring
    exact sq_eq_zero_iff.mp this
  let α := @inner ℝ Plane _ u e1; let β := @inner ℝ Plane _ u e2
  have hαβ : α ^ 2 + β ^ 2 = 1 := by
    dsimp [α, β]; rw [inn_eq, inn_eq]
    have hu_n : px u ^ 2 + py u ^ 2 = 1 := by rw [← nsq_eq, hu, one_pow]
    calc (px u * px e1 + py u * py e1) ^ 2 + (px u * px e2 + py u * py e2) ^ 2
        = px u ^ 2 * (px e1 ^ 2 + px e2 ^ 2) + py u ^ 2 * (py e1 ^ 2 + py e2 ^ 2) +
          2 * px u * py u * (px e1 * py e1 + px e2 * py e2) := by ring
      _ = 1 := by rw [hc1, hc2, hc12]; linarith [hu_n]
  have hα_hi : |α| ≤ 1 / 30 := by
    have h := hstrip p1 hp1 p0 hp0
    rw [← hD_eq, show p1 - p0 = D • e1 by dsimp [e1]; rw [smul_smul, mul_one_div_cancel hD.ne',
      one_smul],
      inner_smul_right, abs_mul, abs_of_pos hD] at h
    have hs1 : |α| ≤ 1 / (10 * (n : ℝ)) := le_of_mul_le_mul_left (by rw [mul_one_div]; exact h) hD
    exact hs1.trans (by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      gcongr; linarith)
  have hβ_lo : (1 : ℝ) / 2 ≤ |β| := by
    have : α ^ 2 ≤ (1 / 30) ^ 2 := by
      rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg α) (by norm_num)).mpr (by linarith)
    have : (1 / 2 : ℝ) ^ 2 ≤ |β| ^ 2 := by rw [sq_abs]; linarith
    exact (sq_le_sq₀ (by norm_num) (abs_nonneg β)).mp this
  have hbdd' : Bornology.IsBounded (convexHull ℝ (Set.range v)) := by
    rw [show convexHull ℝ (Set.range v) =
      convexHull ℝ ((Finset.univ.image v : Finset Plane) : Set Plane) by simp]
    exact bd_hl _
  have hthin : ∀ i : Fin n, |py (v i)| ≤ 1 / (5 * (n : ℝ)) := fun i => by
    have hx0 : 0 ≤ px (v i) := by
      have hd1 := hdiam1 ▸ Metric.dist_le_diam_of_mem hbdd' (subset_convexHull ℝ _ ⟨i, rfl⟩)
        (subset_convexHull ℝ _ hu1)
      have h := (sq_le_sq₀ dist_nonneg zero_le_one).mpr hd1
      rw [dsq_eq] at h; simp only [px_pt, py_pt, sub_zero, one_pow] at h
      have h1 : (px (v i) - 1) ^ 2 ≤ 1 ^ 2 := by linarith [sq_nonneg (py (v i))]
      linarith [(abs_le_of_sq_le_sq' h1 zero_le_one).1]
    have hx1 : px (v i) ≤ 1 := by
      have hd0 := hdiam1 ▸ Metric.dist_le_diam_of_mem hbdd' (subset_convexHull ℝ _ ⟨i, rfl⟩)
        (subset_convexHull ℝ _ hu0)
      have h := (sq_le_sq₀ dist_nonneg zero_le_one).mpr hd0
      rw [dsq_eq] at h; simp only [px_pt, py_pt, sub_zero, one_pow] at h
      have h1 : px (v i) ^ 2 ≤ 1 ^ 2 := by linarith [sq_nonneg (py (v i))]
      exact (abs_le_of_sq_le_sq' h1 zero_le_one).2
    have hprojP : Φ.symm (pt (px (v i)) 0) ∈ P := hmem _ (by
      rw [show pt (px (v i)) 0 = (1 - px (v i)) • pt 0 0 + px (v i) • pt 1 0 by
        apply pt_ext <;> simp [px_pt, py_pt, px_add, py_add, px_smul, py_smul]]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hu0) (subset_convexHull ℝ _ hu1)
        (by linarith) hx0 (by ring))
    have hdiff : Φ.symm (v i) - Φ.symm (pt (px (v i)) 0) = (D * py (v i)) • e2 := by
      calc Φ.symm (v i) - Φ.symm (pt (px (v i)) 0)
          = (Φ.symm (v i) - p0) - (Φ.symm (pt (px (v i)) 0) - p0) := by abel
        _ = (D * py (v i)) • e2 := by rw [haff (v i), haff (pt (px (v i)) 0)]; simp [px_pt, py_pt]
    have h := hstrip _ (hmem _ (subset_convexHull ℝ _ ⟨i, rfl⟩)) _ hprojP
    rw [← hD_eq, hdiff, inner_smul_right, abs_mul, abs_mul, abs_of_pos hD] at h
    have hβy : |py (v i)| * |β| ≤ 1 / (10 * (n : ℝ)) :=
      le_of_mul_le_mul_left (by rw [mul_one_div]; simpa [β, mul_assoc] using h) hD
    have hmul : |py (v i)| * (1 / 2) ≤ |py (v i)| * |β| :=
      mul_le_mul_of_nonneg_left hβ_lo (abs_nonneg _)
    have : |py (v i)| * (1 / 2) ≤ 1 / (10 * (n : ℝ)) := hmul.trans hβy
    rw [show (1 : ℝ) / (5 * (n : ℝ)) = 2 * (1 / (10 * (n : ℝ))) by field_simp; ring]
    linarith
  obtain ⟨m, hm1, hm2, T, r, hr, hnd, hpw, hun, hdm⟩ :=
    thin_bd hn hv hdiam1 hu0 hu1 hthin
  exact ⟨m, hm1, hm2, od_has
    (pullback_sim Φ (one_div_pos.mpr hD)
      (fun p q => by rw [hdist, div_eq_inv_mul, one_div])
      ⟨hr, T, hnd, hpw, hun.trans hveq.symm, hdm⟩)⟩

/-! ### Module 5: Angular-density lower bound `m ≥ n - 2 + |S|`, sharpness, and `2n - 5` bound -/
private lemma sum_cover_ge {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (hab : ∀ k ∈ s, a k ≤ b k) {A B : ℝ} (hAB : A ≤ B)
    (hcov : Set.Icc A B ⊆ ⋃ k ∈ s, Set.Icc (a k) (b k)) :
    B - A ≤ ∑ k ∈ s, (b k - a k) := by
  classical
  induction hs : s.card generalizing s A with
  | zero =>
    rw [Finset.card_eq_zero.mp hs] at hcov
    have := hcov ⟨le_rfl, hAB⟩; simp at this
  | succ c ih =>
    have hnn : ∀ k ∈ s, 0 ≤ b k - a k := fun k hk => sub_nonneg.mpr (hab k hk)
    by_cases heq : A = B
    · rw [heq, sub_self]; exact Finset.sum_nonneg hnn
    · have hlt : A < B := lt_of_le_of_ne hAB heq
      let S0 := s.filter fun k => a k ≤ A ∧ A ≤ b k
      have hS0 : S0.Nonempty := by
        obtain ⟨k, hks, hkA⟩ := Set.mem_iUnion₂.mp (hcov ⟨le_rfl, hAB⟩)
        exact ⟨k, Finset.mem_filter.mpr ⟨hks, hkA⟩⟩
      obtain ⟨k0, hk0S, hmax⟩ := S0.exists_max_image b hS0
      obtain ⟨hk0s, hak0, hAb0⟩ := Finset.mem_filter.mp hk0S
      by_cases hBk0 : B ≤ b k0
      · calc B - A ≤ b k0 - a k0 := by linarith
          _ ≤ ∑ k ∈ s, (b k - a k) := Finset.single_le_sum hnn hk0s
      · have hb0_lt : b k0 < B := not_le.mp hBk0
        have hA_lt_b0 : A < b k0 := lt_of_le_of_ne hAb0 fun hEq => by
          let Spos := s.filter fun k => A < a k
          by_cases hSp : Spos.Nonempty
          · obtain ⟨k1, hk1S, hmin⟩ := Spos.exists_min_image a hSp
            have hak1 : A < a k1 := (Finset.mem_filter.mp hk1S).2; let x := min B ((A + a k1) / 2)
            have hxA : A < x := lt_min hlt (by linarith)
            obtain ⟨k, hks, hkx⟩ := Set.mem_iUnion₂.mp (hcov ⟨hxA.le, min_le_left _ _⟩)
            by_cases hak : a k ≤ A
            · by_cases hbk : A ≤ b k
              · have : b k ≤ b k0 := hmax k (Finset.mem_filter.mpr ⟨hks, hak, hbk⟩)
                linarith [hkx.2]
              · linarith [hkx.1, hkx.2]
            · have := hmin k (Finset.mem_filter.mpr ⟨hks, not_le.mp hak⟩)
              have : x ≤ (A + a k1) / 2 := min_le_right _ _; linarith [hkx.1]
          · obtain ⟨k, hks, hkx⟩ := Set.mem_iUnion₂.mp (hcov ⟨hAB, le_rfl⟩)
            have hak : a k ≤ A := not_lt.mp fun h => hSp ⟨k, Finset.mem_filter.mpr ⟨hks, h⟩⟩
            have : b k ≤ b k0 := hmax k (Finset.mem_filter.mpr ⟨hks, hak, le_trans hAB hkx.2⟩)
            linarith [hkx.2]
        let s' := s.erase k0
        have hcov' : Set.Icc (b k0) B ⊆ ⋃ k ∈ s', Set.Icc (a k) (b k) := by
          have hclosed : IsClosed (⋃ k ∈ s', Set.Icc (a k) (b k)) :=
            s'.finite_toSet.isClosed_biUnion fun _ _ => isClosed_Icc
          have hopen_sub : Set.Ioc (b k0) B ⊆ ⋃ k ∈ s', Set.Icc (a k) (b k) := fun x hx => by
            obtain ⟨k, hks, hkx⟩ := Set.mem_iUnion₂.mp (hcov ⟨(hA_lt_b0.trans hx.1).le, hx.2⟩)
            have hne : k ≠ k0 := fun e => by subst e; linarith [hkx.2, hx.1]
            exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hne, hks⟩) hkx
          intro x hx
          rcases eq_or_lt_of_le hx.1 with rfl | hgt
          · by_contra hnot
            obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl (b k0) hnot
            let y := min B (b k0 + ε / 2); have hy1 : b k0 < y := lt_min hb0_lt (by linarith)
            have hyd : dist y (b k0) < ε := by
              rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy1)]
              linarith [min_le_right B (b k0 + ε / 2)]
            exact hball hyd (hopen_sub ⟨hy1, min_le_left _ _⟩)
          · exact hopen_sub ⟨hgt, hx.2⟩
        have hstep := ih s' (fun k hk => hab k (Finset.mem_of_mem_erase hk)) hb0_lt.le hcov'
          (by rw [Finset.card_erase_of_mem hk0s, hs]; rfl)
        rw [← Finset.add_sum_erase s _ hk0s]; linarith
private lemma seg_cover_bound {P : Set Plane} {m : ℕ} {r : ℝ}
    (h : HasEquidiameterTriangulationOfDiam P m r) {u w : Plane}
    (hseg : segment ℝ u w ⊆ P) : dist u w ≤ (m : ℝ) * r := by
  rcases h with ⟨hr, T, hnd, _, hunion, hdiam⟩
  set L := dist u w
  by_cases hL0 : L = 0
  · rw [hL0]; positivity
  · have hL : 0 < L := lt_of_le_of_ne dist_nonneg (Ne.symm hL0)
    let g (t : ℝ) : Plane := (1 - t / L) • u + (t / L) • w
    have hg_dist : ∀ s t : ℝ, dist (g s) (g t) = |s - t| := fun s t => by
      rw [dist_eq_norm, show g s - g t = ((s - t) / L) • (w - u) by
        simp only [g, sub_div]; module,
        norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hL, ← dist_eq_norm, dist_comm,
        div_mul_cancel₀ _ hL.ne']
    let S (k : Fin m) : Set ℝ := {t ∈ Set.Icc 0 L | g t ∈ T k}
    let a (k : Fin m) : ℝ := @ite _ (S k).Nonempty (Classical.propDecidable _) (sInf (S k)) 0
    let b (k : Fin m) : ℝ := @ite _ (S k).Nonempty (Classical.propDecidable _) (sSup (S k)) 0
    have hbdd_lo : ∀ k, BddBelow (S k) := fun _ => ⟨0, fun _ ht => ht.1.1⟩
    have hbdd_hi : ∀ k, BddAbove (S k) := fun _ => ⟨L, fun _ ht => ht.1.2⟩
    have hab : ∀ k ∈ (Finset.univ : Finset (Fin m)), a k ≤ b k := fun k _ => by
      by_cases hne : (S k).Nonempty
      · simp only [a, b, if_pos hne]
        exact (csInf_le (hbdd_lo k) hne.some_mem).trans (le_csSup (hbdd_hi k) hne.some_mem)
      · simp [a, b, if_neg hne]
    have hlen : ∀ k : Fin m, b k - a k ≤ r := fun k => by
      by_cases hne : (S k).Nonempty
      · simp only [a, b, if_pos hne]
        have hbddT : Bornology.IsBounded (T k) := by
          obtain ⟨p0, p1, p2, _, hTeq⟩ := hnd k; rw [hTeq]; exact bd_tr p0 p1 p2
        have hpair : ∀ s ∈ S k, ∀ t ∈ S k, t - s ≤ r := fun s hs t ht => by
          have hd := hdiam k ▸ Metric.dist_le_diam_of_mem hbddT ht.2 hs.2
          rw [hg_dist] at hd; exact (le_abs_self _).trans hd
        have h1 : ∀ s ∈ S k, sSup (S k) ≤ s + r := fun s hs =>
          csSup_le hne fun t ht => by linarith [hpair s hs t ht]
        have h2 : sSup (S k) - r ≤ sInf (S k) := le_csInf hne fun s hs => by linarith [h1 s hs]
        linarith
      · simp [a, b, if_neg hne, hr.le]
    have hcov : Set.Icc 0 L ⊆ ⋃ k ∈ (Finset.univ : Finset (Fin m)), Set.Icc (a k) (b k) := by
      intro t ht
      have hgP : g t ∈ P := hseg ⟨1 - t / L, t / L,
        sub_nonneg.mpr ((div_le_one hL).mpr ht.2), div_nonneg ht.1 hL.le, by ring, rfl⟩
      rw [← hunion] at hgP
      obtain ⟨k, hgk⟩ := Set.mem_iUnion.mp hgP; have htS : t ∈ S k := ⟨ht, hgk⟩
      have hne : (S k).Nonempty := ⟨t, htS⟩
      refine Set.mem_biUnion (Finset.mem_univ k) ?_
      simp only [a, b, if_pos hne]; exact ⟨csInf_le (hbdd_lo k) htS, le_csSup (hbdd_hi k) htS⟩
    calc L = L - 0 := (sub_zero L).symm
      _ ≤ ∑ k : Fin m, (b k - a k) := sum_cover_ge Finset.univ a b hab hL.le hcov
      _ ≤ ∑ _ : Fin m, r := Finset.sum_le_sum fun k _ => hlen k
      _ = (m : ℝ) * r := by simp [Finset.sum_const]
private noncomputable def vA (u w : Plane) : ℝ :=
  Real.arccos (@inner ℝ Plane _ u w / (‖u‖ * ‖w‖))
private noncomputable def uD (θ : ℝ) : Plane := pt (Real.cos θ) (Real.sin θ)
private lemma nm_ud (θ : ℝ) : ‖uD θ‖ = 1 := by
  have : ‖uD θ‖ ^ 2 = 1 := by rw [nsq_eq]; simp [uD, px_pt, py_pt, Real.cos_sq_add_sin_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using this)
private lemma lagr_pt (u w : Plane) :
    (@inner ℝ Plane _ u w) ^ 2 + (cross 0 u w) ^ 2 = (‖u‖ * ‖w‖) ^ 2 := by
  rw [mul_pow, nsq_eq, nsq_eq, inn_eq]
  unfold cross; simp only [px_zero, py_zero]; ring
private lemma va_cm (u w : Plane) : vA u w = vA w u := by
  unfold vA; rw [real_inner_comm, mul_comm ‖u‖]
private lemma vecAngle_neg_neg (u w : Plane) : vA (-u) (-w) = vA u w := by
  unfold vA; simp
private lemma va_sp {u w : Plane} {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    vA (s • u) (t • w) = vA u w := by
  unfold vA
  rw [inner_smul_left, inner_smul_right, norm_smul, norm_smul, RCLike.conj_to_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs, abs_of_pos ht]
  have h1 := hs.ne'; have h2 := ht.ne'
  congr 1
  rw [show s * (t * @inner ℝ Plane _ u w) = (s * t) * @inner ℝ Plane _ u w by ring,
      show s * ‖u‖ * (t * ‖w‖) = (s * t) * (‖u‖ * ‖w‖) by ring,
      mul_div_mul_left _ _ (mul_ne_zero h1 h2)]
private lemma ang_bds (u w : Plane) : 0 ≤ vA u w ∧ vA u w ≤ Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
private lemma vAng_pos_lt {u w : Plane} (hcr : cross 0 u w ≠ 0) :
    0 < vA u w ∧ vA u w < Real.pi := by
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr fun e => hcr (by subst e; unfold cross; ring)
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr fun e => hcr (by subst e; unfold cross; ring)
  have hprod : 0 < ‖u‖ * ‖w‖ := mul_pos hu hw
  have hlt : (@inner ℝ Plane _ u w) ^ 2 < (‖u‖ * ‖w‖) ^ 2 := by
    nlinarith [lagr_pt u w, sq_pos_of_ne_zero hcr]
  have habs : |@inner ℝ Plane _ u w| < ‖u‖ * ‖w‖ := by
    rw [← sq_abs] at hlt; exact (sq_lt_sq₀ (abs_nonneg _) hprod.le).mp hlt
  have h1 : -1 < @inner ℝ Plane _ u w / (‖u‖ * ‖w‖) := by
    rw [lt_div_iff₀ hprod]; linarith [(abs_lt.mp habs).1]
  have h2 : @inner ℝ Plane _ u w / (‖u‖ * ‖w‖) < 1 := by
    rw [div_lt_one hprod]; exact (abs_lt.mp habs).2
  exact ⟨Real.arccos_pos.mpr h2, Real.arccos_lt_pi.mpr h1⟩
private lemma vA_a {u m w : Plane} (hm : m ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0)
    (hum : 0 ≤ cross 0 u m) (hmw : 0 ≤ cross 0 m w) (huw : 0 ≤ cross 0 u w)
    (hnot_opp : ¬ (cross 0 u m = 0 ∧ @inner ℝ Plane _ u m < 0) ∧
                ¬ (cross 0 m w = 0 ∧ @inner ℝ Plane _ m w < 0)) :
    vA u m + vA m w = vA u w := by
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu; have hnm : 0 < ‖m‖ := norm_pos_iff.mpr hm
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let u' := (1 / ‖u‖) • u; let m' := (1 / ‖m‖) • m; let w' := (1 / ‖w‖) • w
  have heq1 : vA u' m' = vA u m := va_sp (by positivity) (by positivity)
  have heq2 : vA m' w' = vA m w := va_sp (by positivity) (by positivity)
  have heq3 : vA u' w' = vA u w := va_sp (by positivity) (by positivity)
  rw [← heq1, ← heq2, ← heq3]
  have hn1 : ‖u'‖ = 1 := by simp [u', norm_smul, inv_mul_cancel₀ hnu.ne']
  have hn2 : ‖m'‖ = 1 := by simp [m', norm_smul, inv_mul_cancel₀ hnm.ne']
  have hn3 : ‖w'‖ = 1 := by simp [w', norm_smul, inv_mul_cancel₀ hnw.ne']
  have hcr_sc : ∀ a b : Plane, ∀ s t : ℝ, cross 0 (s • a) (t • b) = s * t * cross 0 a b :=
    fun a b s t => by unfold cross; simp only [px_smul, py_smul, px_zero, py_zero]; ring
  have c1 : 0 ≤ cross 0 u' m' := by rw [hcr_sc]; exact mul_nonneg (by positivity) hum
  have c2 : 0 ≤ cross 0 m' w' := by rw [hcr_sc]; exact mul_nonneg (by positivity) hmw
  have c3 : 0 ≤ cross 0 u' w' := by rw [hcr_sc]; exact mul_nonneg (by positivity) huw
  let α := vA u' m'; let β := vA m' w'
  have hcos_a : Real.cos α = @inner ℝ Plane _ u' m' := by
    dsimp [α, vA]; rw [hn1, hn2, mul_one, div_one]; refine Real.cos_arccos ?_ ?_
    · have := lagr_pt u' m'; rw [hn1, hn2, mul_one] at this
      nlinarith [sq_nonneg (cross 0 u' m')]
    · have := lagr_pt u' m'; rw [hn1, hn2, mul_one] at this
      nlinarith [sq_nonneg (cross 0 u' m')]
  have hcos_b : Real.cos β = @inner ℝ Plane _ m' w' := by
    dsimp [β, vA]; rw [hn2, hn3, mul_one, div_one]
    have := lagr_pt m' w'; rw [hn2, hn3, mul_one] at this
    exact Real.cos_arccos (by nlinarith [sq_nonneg (cross 0 m' w')])
      (by nlinarith [sq_nonneg (cross 0 m' w')])
  have hsin_a : Real.sin α = cross 0 u' m' := by
    have hs : 0 ≤ Real.sin α := Real.sin_nonneg_of_mem_Icc (ang_bds u' m')
    have hsq : Real.sin α ^ 2 = cross 0 u' m' ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq α; have h2 := lagr_pt u' m'
      rw [hn1, hn2, mul_one, ← hcos_a] at h2; linarith
    exact (sq_eq_sq₀ hs c1).mp hsq
  have hsin_b : Real.sin β = cross 0 m' w' := by
    have hs : 0 ≤ Real.sin β := Real.sin_nonneg_of_mem_Icc (ang_bds m' w')
    have hsq : Real.sin β ^ 2 = cross 0 m' w' ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq β; have h2 := lagr_pt m' w'
      rw [hn2, hn3, mul_one, ← hcos_b] at h2; linarith
    exact (sq_eq_sq₀ hs c2).mp hsq
  have hm_sq : px m' ^ 2 + py m' ^ 2 = 1 := by rw [← nsq_eq, hn2, one_pow]
  have hcos_ab : Real.cos (α + β) = @inner ℝ Plane _ u' w' := by
    rw [Real.cos_add, hcos_a, hcos_b, hsin_a, hsin_b,
      inn_eq, inn_eq, inn_eq]
    unfold cross; simp only [px_zero, py_zero, sub_zero]
    calc (px u' * px m' + py u' * py m') * (px m' * px w' + py m' * py w') -
          (px u' * py m' - py u' * px m') * (px m' * py w' - py m' * px w')
        = (px m' ^ 2 + py m' ^ 2) * (px u' * px w' + py u' * py w') := by ring
      _ = px u' * px w' + py u' * py w' := by rw [hm_sq, one_mul]
  have hsin_ab : Real.sin (α + β) = cross 0 u' w' := by
    rw [Real.sin_add, hsin_a, hcos_b, hcos_a, hsin_b, inn_eq, inn_eq]
    unfold cross; simp only [px_zero, py_zero, sub_zero]
    calc (px u' * py m' - py u' * px m') * (px m' * px w' + py m' * py w') +
          (px u' * px m' + py u' * py m') * (px m' * py w' - py m' * px w')
        = (px m' ^ 2 + py m' ^ 2) * (px u' * py w' - py u' * px w') := by ring
      _ = px u' * py w' - py u' * px w' := by rw [hm_sq, one_mul]
  have hα_lt : α < Real.pi := by
    by_cases h0 : cross 0 u m = 0
    · have hinn : 0 ≤ @inner ℝ Plane _ u m := not_lt.mp fun h => hnot_opp.1 ⟨h0, h⟩
      have : 0 ≤ Real.cos α := by
        rw [hcos_a]; dsimp [u', m']; rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        exact mul_nonneg (by positivity) (mul_nonneg (by positivity) hinn)
      by_contra hge
      have heq : α = Real.pi := le_antisymm (ang_bds u' m').2 (not_lt.mp hge)
      rw [heq, Real.cos_pi] at this; linarith
    · rw [show α = vA u m from heq1]; exact (vAng_pos_lt h0).2
  have hβ_lt : β < Real.pi := by
    by_cases h0 : cross 0 m w = 0
    · have hinn : 0 ≤ @inner ℝ Plane _ m w := not_lt.mp fun h => hnot_opp.2 ⟨h0, h⟩
      have : 0 ≤ Real.cos β := by
        rw [hcos_b]; dsimp [m', w']; rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        exact mul_nonneg (by positivity) (mul_nonneg (by positivity) hinn)
      by_contra hge
      have heq : β = Real.pi := le_antisymm (ang_bds m' w').2 (not_lt.mp hge)
      rw [heq, Real.cos_pi] at this; linarith
    · rw [show β = vA m w from heq2]; exact (vAng_pos_lt h0).2
  have hab_le_pi : α + β ≤ Real.pi := by
    by_contra hgt
    have hlt2 : α + β < 2 * Real.pi := by linarith
    have : Real.sin (α + β) < 0 := by
      have : Real.sin (α + β) = -Real.sin (α + β - Real.pi) := by
        linarith [Real.sin_sub_pi (α + β)]
      have hsp : 0 < Real.sin (α + β - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      linarith
    linarith
  have hab_nn : 0 ≤ α + β := add_nonneg (ang_bds _ _).1 (ang_bds _ _).1
  change α + β = Real.arccos (@inner ℝ Plane _ u' w' / (‖u'‖ * ‖w'‖))
  rw [hn1, hn3, mul_one, div_one, ← hcos_ab, Real.arccos_cos hab_nn hab_le_pi]
private lemma tri_ang_sum {a b c : Plane} (hnd : cross a b c ≠ 0) :
    vA (b - a) (c - a) + vA (c - b) (a - b) + vA (a - c) (b - c) =
      Real.pi := by
  have hpos_case : ∀ p q r : Plane, 0 < cross p q r →
      vA (q - p) (r - p) + vA (r - q) (p - q) + vA (p - r) (q - r) =
        Real.pi := by
    intro p q r hcr
    let u := q - p; let m := r - p; let w := r - q; let z := p - q
    have c_um : cross 0 u m = cross p q r := by
      dsimp [u, m]; unfold cross; simp only [px_sub, py_sub, px_zero, py_zero]; ring
    have c_mw : cross 0 m w = cross p q r := by
      dsimp [m, w]; unfold cross; simp only [px_sub, py_sub, px_zero, py_zero]; ring
    have c_uw : cross 0 u w = cross p q r := by
      dsimp [u, w]; unfold cross; simp only [px_sub, py_sub, px_zero, py_zero]; ring
    have c_wz : cross 0 w z = cross p q r := by
      dsimp [w, z]; unfold cross; simp only [px_sub, py_sub, px_zero, py_zero]; ring
    have c_uz : cross 0 u z = 0 := by
      dsimp [u, z]; unfold cross; simp only [px_sub, py_sub, px_zero, py_zero]; ring
    have hu : u ≠ 0 := fun e => hcr.ne' (by rw [← c_um, e]; unfold cross; ring)
    have hm : m ≠ 0 := fun e => hcr.ne' (by rw [← c_um, e]; unfold cross; ring)
    have hw : w ≠ 0 := fun e => hcr.ne' (by rw [← c_mw, e]; unfold cross; ring)
    have hz : z ≠ 0 := fun e => hcr.ne' (by rw [← c_wz, e]; unfold cross; ring)
    have e1 := vA_a hm hu hw (by linarith) (by linarith) (by linarith)
      ⟨fun h => hcr.ne' (c_um ▸ h.1), fun h => hcr.ne' (c_mw ▸ h.1)⟩
    have e2 := vA_a hw hu hz (by linarith) (by linarith) (by linarith)
      ⟨fun h => hcr.ne' (c_uw ▸ h.1), fun h => hcr.ne' (c_wz ▸ h.1)⟩
    have euz : vA u z = Real.pi := by
      have : z = -u := by dsimp [u, z]; abel
      rw [this]; unfold vA
      have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
      rw [inner_neg_right, real_inner_self_eq_norm_mul_norm, norm_neg,
        neg_div, div_self (mul_ne_zero hnu.ne' hnu.ne'), Real.arccos_neg_one]
    have emw : vA m w = vA (p - r) (q - r) := by
      rw [← vecAngle_neg_neg m w, show -m = p - r by dsimp [m]; abel,
        show -w = q - r by dsimp [w]; abel]
    linarith
  rcases lt_or_gt_of_ne hnd with hn | hp
  · have := hpos_case a c b (by rw [cs12]; linarith)
    rw [va_cm (c - a) (b - a), va_cm (b - c) (a - c),
      va_cm (a - b) (c - b)] at this
    linarith
  · exact hpos_case a b c hp
private lemma vA_cn {u w x y : Plane} (hcr : 0 < cross 0 u w)
    (hx : x ≠ 0) (hy : y ≠ 0) (hux : 0 ≤ cross 0 u x) (hxw : 0 ≤ cross 0 x w)
    (huy : 0 ≤ cross 0 u y) (hyw : 0 ≤ cross 0 y w) :
    vA x y ≤ vA u w := by
  have hu : u ≠ 0 := fun e => hcr.ne' (by subst e; unfold cross; ring)
  have hw : w ≠ 0 := fun e => hcr.ne' (by subst e; unfold cross; ring)
  have hno : ∀ p : Plane, p ≠ 0 → 0 ≤ cross 0 u p → 0 ≤ cross 0 p w →
      ¬ (cross 0 u p = 0 ∧ @inner ℝ Plane _ u p < 0) ∧
      ¬ (cross 0 p w = 0 ∧ @inner ℝ Plane _ p w < 0) := fun p hp h1 h2 => by
    have hcol : ∀ q r : Plane, q ≠ 0 → cross 0 q r = 0 → @inner ℝ Plane _ q r < 0 →
        ∃ t : ℝ, t < 0 ∧ r = t • q := fun q r hq h0 hinn => by
      let t := @inner ℝ Plane _ q r / ‖q‖ ^ 2
      have hnq : 0 < ‖q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hq)
      refine ⟨t, div_neg_of_neg_of_pos hinn hnq, pt_ext ?_ ?_⟩
      · simp only [px_smul, t]; rw [nsq_eq] at hnq ⊢; rw [inn_eq]
        unfold cross at h0; simp only [px_zero, py_zero, sub_zero] at h0
        rw [div_mul_eq_mul_div, eq_div_iff hnq.ne']; linear_combination -py q * h0
      · simp only [py_smul, t]; rw [nsq_eq] at hnq ⊢; rw [inn_eq]
        unfold cross at h0; simp only [px_zero, py_zero, sub_zero] at h0
        rw [div_mul_eq_mul_div, eq_div_iff hnq.ne']; linear_combination px q * h0
    refine ⟨fun ⟨e0, ei⟩ => ?_, fun ⟨e0, ei⟩ => ?_⟩
    · obtain ⟨t, ht, rfl⟩ := hcol u p hu e0 ei
      have : cross 0 (t • u) w = t * cross 0 u w := by
        unfold cross; simp only [px_smul, py_smul, px_zero, py_zero]; ring
      rw [this] at h2; nlinarith
    · rw [show cross 0 p w = -cross 0 w p by unfold cross; ring] at e0
      obtain ⟨t, ht, rfl⟩ := hcol w p hw (by linarith) (by rwa [real_inner_comm])
      have : cross 0 u (t • w) = t * cross 0 u w := by
        unfold cross; simp only [px_smul, py_smul, px_zero, py_zero]; ring
      rw [this] at h1; nlinarith
  have hord : ∀ p q : Plane, p ≠ 0 → q ≠ 0 →
      0 ≤ cross 0 u p → 0 ≤ cross 0 p w → 0 ≤ cross 0 u q → 0 ≤ cross 0 q w →
      0 ≤ cross 0 p q → vA p q ≤ vA u w := by
    intro p q hp hq hup hpw huq hqw hpq
    have e1 := vA_a hp hu hw hup hpw hcr.le (hno p hp hup hpw)
    have e2 : vA p q + vA q w = vA p w := by
      refine vA_a hq hp hw hpq hqw hpw ⟨fun ⟨e0, ei⟩ => ?_, (hno q hq huq hqw).2⟩
      let t := @inner ℝ Plane _ p q / ‖p‖ ^ 2
      have hnp : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp)
      have ht : t < 0 := div_neg_of_neg_of_pos ei hnp
      have hqe : q = t • p := by
        unfold cross at e0; simp only [px_zero, py_zero, sub_zero] at e0; rw [nsq_eq] at hnp
        refine pt_ext ?_ ?_
        · simp only [px_smul, t]; rw [nsq_eq, inn_eq, div_mul_eq_mul_div,
            eq_div_iff hnp.ne']; linear_combination -py p * e0
        · simp only [py_smul, t]; rw [nsq_eq, inn_eq, div_mul_eq_mul_div,
            eq_div_iff hnp.ne']; linear_combination px p * e0
      rw [hqe] at huq hqw
      have s1 : cross 0 u (t • p) = t * cross 0 u p := by
        unfold cross; simp [px_smul, py_smul, px_zero, py_zero]; ring
      have s2 : cross 0 (t • p) w = t * cross 0 p w := by
        unfold cross; simp [px_smul, py_smul, px_zero, py_zero]; ring
      rw [s1] at huq; rw [s2] at hqw
      have z1 : cross 0 u p = 0 := le_antisymm (nonpos_of_mul_nonneg_right huq ht) hup
      have z2 : cross 0 p w = 0 := le_antisymm (nonpos_of_mul_nonneg_right hqw ht) hpw
      have hid : (px p ^ 2 + py p ^ 2) * cross 0 u w =
          (px u * px p + py u * py p) * cross 0 p w +
          (px p * px w + py p * py w) * cross 0 u p := by
        unfold cross; simp [px_zero, py_zero]; ring
      simp only [z1, z2, mul_zero, add_zero, ← nsq_eq] at hid
      exact hcr.ne' ((mul_eq_zero.mp hid).resolve_left hnp.ne')
    linarith [(ang_bds u p).1, (ang_bds q w).1]
  rcases le_total 0 (cross 0 x y) with h | h
  · exact hord x y hx hy hux hxw huy hyw h
  · rw [va_cm]
    exact hord y x hy hx huy hyw hux hxw (by
      rw [show cross 0 y x = -cross 0 x y by unfold cross; ring]; linarith)
private lemma vecAngle_unitDir {θ₁ θ₂ : ℝ} (h1 : θ₁ ≤ θ₂) (h2 : θ₂ - θ₁ ≤ Real.pi) :
    vA (uD θ₁) (uD θ₂) = θ₂ - θ₁ := by
  unfold vA; rw [nm_ud, nm_ud, mul_one, div_one, inn_eq]
  simp only [uD, px_pt, py_pt]
  rw [show Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂ = Real.cos (θ₂ - θ₁) by
    rw [Real.cos_sub]; ring]
  exact Real.arccos_cos (by linarith) h2
private lemma exists_unitDir_eq {u : Plane} (hu : u ≠ 0) :
    ∃ θ : ℝ, uD θ = (1 / ‖u‖) • u := by
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu; let x := px u / ‖u‖; let y := py u / ‖u‖
  have hxy : x ^ 2 + y ^ 2 = 1 := by dsimp [x, y]; have := hn.ne'; field_simp; rw [← nsq_eq]
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y]
  let α := Real.arccos x; have hca : Real.cos α = x := Real.cos_arccos hx1 hx2
  have hsa : Real.sin α ^ 2 = y ^ 2 := by
    have := Real.sin_sq_add_cos_sq α; rw [hca] at this; linarith
  have hs_nn : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_mem_Icc ⟨Real.arccos_nonneg x, Real.arccos_le_pi x⟩
  by_cases hy : 0 ≤ y
  · refine ⟨α, pt_ext ?_ ?_⟩
    · simp [uD, px_pt, px_smul, hca, x, div_eq_inv_mul]
    · simp [uD, py_pt, py_smul, (sq_eq_sq₀ hs_nn hy).mp hsa, y, div_eq_inv_mul]
  · refine ⟨-α, pt_ext ?_ ?_⟩
    · simp [uD, px_pt, px_smul, Real.cos_neg, hca, x, div_eq_inv_mul]
    · have : Real.sin α = -y := (sq_eq_sq₀ hs_nn (by linarith)).mp (by linarith)
      simp [uD, py_pt, py_smul, Real.sin_neg, this, y, div_eq_inv_mul]
private noncomputable def vAn (a b c p : Plane) : ℝ :=
  @ite _ (p = a) (Classical.propDecidable _) (vA (b - a) (c - a))
    (@ite _ (p = b) (Classical.propDecidable _) (vA (c - b) (a - b))
      (@ite _ (p = c) (Classical.propDecidable _) (vA (a - c) (b - c)) 0))
private lemma arc_cover_ge {m : ℕ} (a b c : Fin m → Plane)
    (hcr : ∀ k, 0 < cross (a k) (b k) (c k)) {p : Plane} {θ₀ θ₁ : ℝ}
    (hθ_pos : 0 < θ₁ - θ₀) (hθ_pi : θ₁ - θ₀ ≤ Real.pi)
    (hcov : ∃ ε : ℝ, 0 < ε ∧ ∀ θ ∈ Set.Icc θ₀ θ₁,
      ∃ k : Fin m, (p = a k ∨ p = b k ∨ p = c k) ∧ p + ε • uD θ ∈ tri (a k) (b k) (c k)) :
    θ₁ - θ₀ ≤ ∑ k : Fin m, vAn (a k) (b k) (c k) p := by
  obtain ⟨ε, hε, hcovε⟩ := hcov
  have hcone_bound : ∀ k : Fin m, ∀ θ' θ'' : ℝ,
      θ' ∈ Set.Icc θ₀ θ₁ → θ'' ∈ Set.Icc θ₀ θ₁ → θ' ≤ θ'' →
      (p = a k ∨ p = b k ∨ p = c k) →
      p + ε • uD θ' ∈ tri (a k) (b k) (c k) →
      p + ε • uD θ'' ∈ tri (a k) (b k) (c k) →
      θ'' - θ' ≤ vAn (a k) (b k) (c k) p := by
    intro k θ' θ'' h1 h2 hle hvert hm1 hm2
    have hstep : ∀ q r s : Plane, 0 < cross q r s →
        q + ε • uD θ' ∈ tri q r s → q + ε • uD θ'' ∈ tri q r s →
        θ'' - θ' ≤ vA (r - q) (s - q) := by
      intro q r s hqrs g1 g2; rw [mt_pos hqrs] at g1 g2
      have hconv1 : ∀ θ, 0 ≤ cross q r (q + ε • uD θ) →
          0 ≤ cross 0 (r - q) (uD θ) := fun θ h => by
        have : cross q r (q + ε • uD θ) = ε * cross 0 (r - q) (uD θ) := by
          unfold cross px py
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul]
          ring
        rw [this] at h; exact (mul_nonneg_iff_of_pos_left hε).mp h
      have hconv2 : ∀ θ, 0 ≤ cross s q (q + ε • uD θ) →
          0 ≤ cross 0 (uD θ) (s - q) := fun θ h => by
        have : cross s q (q + ε • uD θ) = ε * cross 0 (uD θ) (s - q) := by
          unfold cross px py
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul]
          ring
        rw [this] at h; exact (mul_nonneg_iff_of_pos_left hε).mp h
      have hcr0 : 0 < cross 0 (r - q) (s - q) := by
        rwa [show cross 0 (r - q) (s - q) = cross q r s by
          unfold cross; simp only [px_sub, py_sub, px_zero, py_zero]; ring]
      have hud : ∀ θ, uD θ ≠ 0 := fun θ e => by
        have := nm_ud θ; rw [e, norm_zero] at this; norm_num at this
      rw [← vecAngle_unitDir hle (by linarith [h1.1, h2.2])]
      exact vA_cn hcr0 (hud θ') (hud θ'')
        (hconv1 θ' g1.2.2) (hconv2 θ' g1.2.1) (hconv1 θ'' g2.2.2) (hconv2 θ'' g2.2.1)
    have hne_ab : a k ≠ b k := fun e => (hcr k).ne' (by rw [e]; unfold cross; ring)
    have hne_ac : a k ≠ c k := fun e => (hcr k).ne' (by rw [e]; unfold cross; ring)
    have hne_bc : b k ≠ c k := fun e => (hcr k).ne' (by rw [e]; unfold cross; ring)
    rcases hvert with rfl | rfl | rfl
    · simp only [vAn, ↓reduceIte]; exact hstep _ _ _ (hcr k) hm1 hm2
    · simp only [vAn, if_neg hne_ab.symm, ↓reduceIte]
      exact hstep (b k) (c k) (a k) (by rw [cr_cyc]; exact hcr k)
        (by rwa [tr_cy]) (by rwa [tr_cy])
    · simp only [vAn, if_neg hne_ac.symm, if_neg hne_bc.symm, ↓reduceIte]
      exact hstep (c k) (a k) (b k) (by rw [← cr_cyc]; exact hcr k)
        (by rwa [← tr_cy]) (by rwa [← tr_cy])
  let S (k : Fin m) : Set ℝ :=
    {θ ∈ Set.Icc θ₀ θ₁ | (p = a k ∨ p = b k ∨ p = c k) ∧ p + ε • uD θ ∈ tri (a k) (b k) (c k)}
  let α (k : Fin m) : ℝ := @ite _ (S k).Nonempty (Classical.propDecidable _) (sInf (S k)) 0
  let β (k : Fin m) : ℝ := @ite _ (S k).Nonempty (Classical.propDecidable _) (sSup (S k)) 0
  have hlo : ∀ k, BddBelow (S k) := fun _ => ⟨θ₀, fun _ h => h.1.1⟩
  have hhi : ∀ k, BddAbove (S k) := fun _ => ⟨θ₁, fun _ h => h.1.2⟩
  have hab : ∀ k ∈ (Finset.univ : Finset (Fin m)), α k ≤ β k := fun k _ => by
    by_cases hne : (S k).Nonempty
    · simp only [α, β, if_pos hne]
      exact (csInf_le (hlo k) hne.some_mem).trans (le_csSup (hhi k) hne.some_mem)
    · simp [α, β, if_neg hne]
  have hlen : ∀ k : Fin m, β k - α k ≤ vAn (a k) (b k) (c k) p := fun k => by
    by_cases hne : (S k).Nonempty
    · simp only [α, β, if_pos hne]
      set A := vAn (a k) (b k) (c k) p
      have h1 : ∀ s ∈ S k, sSup (S k) ≤ s + A := fun s hs =>
        csSup_le hne fun t ht => by
          rcases le_total s t with hst | hts
          · linarith [hcone_bound k s t hs.1 ht.1 hst hs.2.1 hs.2.2 ht.2.2]
          · have hA_nn : 0 ≤ A := by
              dsimp [A, vAn]
              split_ifs <;> first | exact (ang_bds _ _).1 | exact le_rfl
            linarith
      have h2 : sSup (S k) - A ≤ sInf (S k) := le_csInf hne fun s hs => by linarith [h1 s hs]
      linarith
    · simp only [α, β, if_neg hne, sub_self, vAn]
      split_ifs <;> first | exact (ang_bds _ _).1 | exact le_rfl
  have hcov' : Set.Icc θ₀ θ₁ ⊆ ⋃ k ∈ (Finset.univ : Finset (Fin m)), Set.Icc (α k) (β k) := by
    intro θ hθ
    obtain ⟨k, hv, hm⟩ := hcovε θ hθ; have hmem : θ ∈ S k := ⟨hθ, hv, hm⟩
    have hne : (S k).Nonempty := ⟨θ, hmem⟩
    refine Set.mem_biUnion (Finset.mem_univ k) ?_
    simp only [α, β, if_pos hne]; exact ⟨csInf_le (hlo k) hmem, le_csSup (hhi k) hmem⟩
  calc θ₁ - θ₀ ≤ ∑ k : Fin m, (β k - α k) :=
        sum_cover_ge Finset.univ α β hab (by linarith) hcov'
    _ ≤ ∑ k : Fin m, vAn (a k) (b k) (c k) p := Finset.sum_le_sum fun k _ => hlen k
private lemma ccw_ang_sum {n : ℕ} (hn : 3 ≤ n) {v : Fin n → Plane} (hv : iCW v) :
    let prv (i : Fin n) : Fin n := ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (by omega)⟩
    ∑ i : Fin n, vA (v (cNx i) - v i) (v (prv i) - v i) =
      ((n - 2 : ℕ) : ℝ) * Real.pi := by
  induction n with
  | zero => omega
  | succ n ih =>
    intro prv
    have hnxt_lt : ∀ (i : Fin (n + 1)) (hi : i.1 < n),
        cNx i = ⟨i.1 + 1, Nat.succ_lt_succ hi⟩ := fun i hi =>
      Fin.ext (by dsimp [cNx]; exact Nat.mod_eq_of_lt (Nat.succ_lt_succ hi))
    have hnxt_last : cNx (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) =
        ⟨0, Nat.succ_pos n⟩ :=
      Fin.ext (by dsimp [cNx]; exact Nat.mod_self _)
    have hprv_pos : ∀ (i : Fin (n + 1)) (hi : 0 < i.1),
        prv i = ⟨i.1 - 1, by have := i.2; omega⟩ := fun i hi => Fin.ext (by
      have hi2 := i.2; change (i.1 + (n + 1) - 1) % (n + 1) = i.1 - 1
      rw [show i.1 + (n + 1) - 1 = (i.1 - 1) + (n + 1) by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega))
    have hprv_0 : prv ⟨0, by omega⟩ = ⟨n, by omega⟩ := Fin.ext (by
      dsimp [prv]; simp [Nat.mod_eq_of_lt (Nat.lt_succ_self n)])
    by_cases hn3 : n = 2
    · subst hn3; rw [Fin.sum_univ_three]
      have e0n : cNx (0 : Fin 3) = 1 := hnxt_lt 0 (by norm_num)
      have e0p : prv (0 : Fin 3) = 2 := hprv_0
      have e1n : cNx (1 : Fin 3) = 2 := hnxt_lt 1 (by norm_num)
      have e1p : prv (1 : Fin 3) = 0 := hprv_pos 1 (by norm_num)
      have e2n : cNx (2 : Fin 3) = 0 := hnxt_last
      have e2p : prv (2 : Fin 3) = 1 := hprv_pos 2 (by norm_num); rw [e0n, e0p, e1n, e1p, e2n, e2p]
      simpa using tri_ang_sum (hv 0 1 2 (Fin.mk_lt_mk.mpr (by norm_num))
        (Fin.mk_lt_mk.mpr (by norm_num))).ne'
    · have hn_ge : 3 ≤ n := by omega
      let v' (j : Fin n) : Plane := v j.castSucc
      have hv' : iCW v' := fun i j k hij hjk => hv i.castSucc j.castSucc k.castSucc hij hjk
      let prv' (j : Fin n) : Fin n := ⟨(j.1 + n - 1) % n, Nat.mod_lt _ (by omega)⟩
      have hih := ih hn_ge hv'
      have hsplit0 : vA (v ⟨1, by omega⟩ - v ⟨0, by omega⟩)
            (v ⟨n - 1, by omega⟩ - v ⟨0, by omega⟩) +
          vA (v ⟨n - 1, by omega⟩ - v ⟨0, by omega⟩)
            (v ⟨n, by omega⟩ - v ⟨0, by omega⟩) =
          vA (v ⟨1, by omega⟩ - v ⟨0, by omega⟩)
            (v ⟨n, by omega⟩ - v ⟨0, by omega⟩) := by
        have c1 := hv ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨n - 1, by omega⟩
          (by change 0 < 1; omega) (by change 1 < n - 1; omega)
        have c2 := hv ⟨0, by omega⟩ ⟨n - 1, by omega⟩ ⟨n, by omega⟩
          (by change 0 < n - 1; omega) (by change n - 1 < n; omega)
        have c3 := hv ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨n, by omega⟩
          (by change 0 < 1; omega) (by change 1 < n; omega)
        have hc : ∀ i j : Fin (n + 1),
            cross 0 (v i - v ⟨0, by omega⟩) (v j - v ⟨0, by omega⟩) =
            cross (v ⟨0, by omega⟩) (v i) (v j) := fun i j => by
          unfold cross; simp only [px_sub, py_sub, px_zero, py_zero]; ring
        have hne : ∀ i : Fin (n + 1), 0 < i.1 → v i - v ⟨0, by omega⟩ ≠ 0 := fun i hi e =>
          (show i ≠ ⟨0, by omega⟩ from fun h => hi.ne' (congrArg Fin.val h))
            (cw_ij hn hv (sub_eq_zero.mp e))
        exact vA_a (hne ⟨n - 1, by omega⟩ (show 0 < n - 1 by omega))
          (hne ⟨1, by omega⟩ (show 0 < 1 by omega)) (hne ⟨n, by omega⟩ (show 0 < n by omega))
          (by rw [hc]; exact c1.le) (by rw [hc]; exact c2.le) (by rw [hc]; exact c3.le)
          ⟨fun h => c1.ne' (hc _ _ ▸ h.1), fun h => c2.ne' (hc _ _ ▸ h.1)⟩
      have hsplit_last : vA (v ⟨n, by omega⟩ - v ⟨n - 1, by omega⟩)
            (v ⟨0, by omega⟩ - v ⟨n - 1, by omega⟩) +
          vA (v ⟨0, by omega⟩ - v ⟨n - 1, by omega⟩)
            (v ⟨n - 2, by omega⟩ - v ⟨n - 1, by omega⟩) =
          vA (v ⟨n, by omega⟩ - v ⟨n - 1, by omega⟩)
            (v ⟨n - 2, by omega⟩ - v ⟨n - 1, by omega⟩) := by
        have hc : ∀ i j : Fin (n + 1),
            cross 0 (v i - v ⟨n - 1, by omega⟩) (v j - v ⟨n - 1, by omega⟩) =
            cross (v ⟨n - 1, by omega⟩) (v i) (v j) := fun i j => by
          unfold cross; simp only [px_sub, py_sub, px_zero, py_zero]; ring
        have c1 : 0 < cross (v ⟨n - 1, by omega⟩) (v ⟨n, by omega⟩) (v ⟨0, by omega⟩) := by
          rw [cr_cyc]
          exact hv ⟨0, by omega⟩ ⟨n - 1, by omega⟩ ⟨n, by omega⟩
            (by change 0 < n - 1; omega) (by change n - 1 < n; omega)
        have c2 : 0 < cross (v ⟨n - 1, by omega⟩) (v ⟨0, by omega⟩) (v ⟨n - 2, by omega⟩) := by
          rw [← cr_cyc]
          exact hv ⟨0, by omega⟩ ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
            (by change 0 < n - 2; omega) (by change n - 2 < n - 1; omega)
        have c3 : 0 < cross (v ⟨n - 1, by omega⟩) (v ⟨n, by omega⟩) (v ⟨n - 2, by omega⟩) := by
          rw [cr_cyc]
          exact hv ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ ⟨n, by omega⟩
            (by change n - 2 < n - 1; omega) (by change n - 1 < n; omega)
        have hne : ∀ i : Fin (n + 1), i.1 ≠ n - 1 →
            v i - v ⟨n - 1, by omega⟩ ≠ 0 := fun i hi e =>
          hi (congrArg Fin.val (cw_ij hn hv (sub_eq_zero.mp e)))
        exact vA_a (hne ⟨0, by omega⟩ (show 0 ≠ n - 1 by omega))
          (hne ⟨n, by omega⟩ (show n ≠ n - 1 by omega))
          (hne ⟨n - 2, by omega⟩ (show n - 2 ≠ n - 1 by omega))
          (by rw [hc]; exact c1.le) (by rw [hc]; exact c2.le) (by rw [hc]; exact c3.le)
          ⟨fun h => c1.ne' (hc _ _ ▸ h.1), fun h => c2.ne' (hc _ _ ▸ h.1)⟩
      have hear := tri_ang_sum (hv ⟨0, by omega⟩ ⟨n - 1, by omega⟩ ⟨n, by omega⟩
        (by change 0 < n - 1; omega) (by change n - 1 < n; omega)).ne'
      rw [Fin.sum_univ_castSucc]
      have hdiff : (∑ i : Fin n, vA (v (cNx i.castSucc) - v i.castSucc)
            (v (prv i.castSucc) - v i.castSucc)) -
          (∑ i : Fin n, vA (v' (cNx i) - v' i) (v' (prv' i) - v' i)) =
          vA (v ⟨n - 1, by omega⟩ - v ⟨0, by omega⟩) (v ⟨n, by omega⟩ - v ⟨0, by omega⟩) +
          vA (v ⟨n, by omega⟩ - v ⟨n - 1, by omega⟩)
            (v ⟨0, by omega⟩ - v ⟨n - 1, by omega⟩) := by
        rw [← Finset.sum_sub_distrib]
        let i0 : Fin n := ⟨0, by omega⟩
        let il : Fin n := ⟨n - 1, by omega⟩
        have hne0l : i0 ≠ il := fun e => by
          have := congrArg Fin.val e; dsimp [i0, il] at this; omega
        have hsub : ({i0, il} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub (fun j _ hnot => by
          have hj0 : 0 < j.1 := by
            have : j ≠ i0 := fun e => hnot (by simp [e])
            have : j.1 ≠ 0 := fun e => this (Fin.ext e); omega
          have hjl : j.1 < n - 1 := by
            have : j ≠ il := fun e => hnot (by simp [e])
            have : j.1 ≠ n - 1 := fun e => this (Fin.ext e); omega
          have e1 : v (cNx j.castSucc) = v' (cNx j) := by
            rw [hnxt_lt j.castSucc (by dsimp; omega)]; dsimp [v']; congr 1
            exact Fin.ext (by dsimp [cNx]; rw [Nat.mod_eq_of_lt (by omega)])
          have e2 : v (prv j.castSucc) = v' (prv' j) := by
            rw [hprv_pos j.castSucc hj0]; dsimp [v']; congr 1; apply Fin.ext; dsimp [prv']
            rw [show j.1 + n - 1 = (j.1 - 1) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [e1, e2]; dsimp [v']; ring), Finset.sum_pair hne0l]
        have t0a : cNx i0.castSucc = ⟨1, by omega⟩ := hnxt_lt _ (by dsimp [i0]; omega)
        have t0b : prv i0.castSucc = ⟨n, by omega⟩ := hprv_0
        have t0c : v' (cNx i0) = v ⟨1, by omega⟩ := by
          dsimp [v']; congr 1
          exact Fin.ext (by dsimp [cNx, i0]; exact Nat.mod_eq_of_lt (by omega))
        have t0d : v' (prv' i0) = v ⟨n - 1, by omega⟩ := by
          dsimp [v']; congr 1
          exact Fin.ext (by dsimp [prv', i0]; simp [Nat.mod_eq_of_lt (show n - 1 < n by omega)])
        have tla : cNx il.castSucc = ⟨n, by omega⟩ := Fin.ext (by
          dsimp [cNx, il]; rw [show n - 1 + 1 = n by omega]
          exact Nat.mod_eq_of_lt (Nat.lt_succ_self n))
        have tlb : prv il.castSucc = ⟨n - 2, by omega⟩ := hprv_pos _ (by dsimp [il]; omega)
        have tlc : v' (cNx il) = v ⟨0, by omega⟩ := by
          dsimp [v']; congr 1; apply Fin.ext; dsimp [cNx, il]
          rw [show n - 1 + 1 = n by omega, Nat.mod_self]
        have tld : v' (prv' il) = v ⟨n - 2, by omega⟩ := by
          dsimp [v']; congr 1; apply Fin.ext; dsimp [prv', il]
          rw [show n - 1 + n - 1 = (n - 2) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [t0a, t0b, t0c, t0d, tla, tlb, tlc, tld]; dsimp only [v', i0, il, Fin.castSucc_mk]
        rw [va_cm (v ⟨n - 1, by omega⟩ - v ⟨0, by omega⟩) (v ⟨n, by omega⟩ - v ⟨0,
          by omega⟩)] at hear
        linarith [hsplit0, hsplit_last, hear]
      have hlast_eq : vA (v (cNx (Fin.last n)) - v (Fin.last n))
          (v (prv (Fin.last n)) - v (Fin.last n)) =
          vA (v ⟨0, by omega⟩ - v ⟨n, by omega⟩)
            (v ⟨n - 1, by omega⟩ - v ⟨n, by omega⟩) := by
        have hfl : (Fin.last n : Fin (n + 1)) = ⟨n, by omega⟩ := rfl
        rw [hfl, hnxt_last, hprv_pos ⟨n, by omega⟩ (show 0 < n by omega)]
      rw [hlast_eq]
      have hcast : ((n + 1 - 2 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) + 1 := by
        rw [show n + 1 - 2 = (n - 2) + 1 by omega, Nat.cast_add, Nat.cast_one]
      rw [hcast, add_mul, one_mul]; change _ = _ at hih; linarith
private lemma st_half : ∀ u w p : Plane, u ≠ w → cross u w p = 0 →
    ∃ θ₀ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ θ ∈ Set.Icc θ₀ (θ₀ + Real.pi),
      0 ≤ cross u w (p + ε • uD θ) ∧
      (θ₀ < θ → θ < θ₀ + Real.pi → 0 < cross u w (p + ε • uD θ)) := by
  intro u w p huw h0
  have hne : w - u ≠ 0 := sub_ne_zero.mpr huw.symm; have hnn : 0 < ‖w - u‖ := norm_pos_iff.mpr hne
  obtain ⟨θ₀, hθ₀⟩ := exists_unitDir_eq hne
  refine ⟨θ₀, fun ε hε θ hθ => ?_⟩
  have hpx : px w - px u = ‖w - u‖ * Real.cos θ₀ := by
    have h1 := congrArg px hθ₀; simp only [uD, px_pt, px_smul, px_sub, one_div] at h1
    rw [h1, mul_inv_cancel_left₀ hnn.ne']
  have hpy : py w - py u = ‖w - u‖ * Real.sin θ₀ := by
    have h1 := congrArg py hθ₀; simp only [uD, py_pt, py_smul, py_sub, one_div] at h1
    rw [h1, mul_inv_cancel_left₀ hnn.ne']
  have hval : cross u w (p + ε • uD θ) = ε * ‖w - u‖ * Real.sin (θ - θ₀) := by
    calc cross u w (p + ε • uD θ)
        = cross u w p + ε * ((px w - px u) * Real.sin θ - (py w - py u) * Real.cos θ) := by
          have ex : px (p + ε • uD θ) = px p + ε * Real.cos θ := by simp only [uD, px_add,
            px_smul, px_pt]
          have ey : py (p + ε • uD θ) = py p + ε * Real.sin θ := by simp only [uD, py_add,
            py_smul, py_pt]
          unfold cross; rw [ex, ey]; ring
      _ = ε * ‖w - u‖ * Real.sin (θ - θ₀) := by rw [h0, hpx, hpy, Real.sin_sub]; ring
  rw [hval]
  exact ⟨mul_nonneg (by positivity) (Real.sin_nonneg_of_mem_Icc
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩),
    fun g1 g2 => mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi
      (by linarith) (by linarith))⟩
private lemma st_disj : ∀ u1 w1 u2 w2 p : Plane, u1 ≠ w1 → u2 ≠ w2 →
    cross u1 w1 p = 0 → cross u2 w2 p = 0 →
    (∃ δ > 0, ∀ q, dist q p ≤ δ → ¬ (0 < cross u1 w1 q ∧ 0 < cross u2 w2 q)) →
    ∃ lam : ℝ, lam < 0 ∧ ∀ q, cross u2 w2 q = lam * cross u1 w1 q := by
  intro u1 w1 u2 w2 p h1 h2 z1 z2 ⟨δ, hδ, hno⟩
  let dx1 := px w1 - px u1; let dy1 := py w1 - py u1
  let dx2 := px w2 - px u2; let dy2 := py w2 - py u2
  have hlin : ∀ u w z : Plane, cross u w p = 0 →
      cross u w z = (px w - px u) * (py z - py p) - (py w - py u) * (px z - px p) :=
    fun u w z hz => by
      have hsub : cross u w z - cross u w p =
          (px w - px u) * (py z - py p) - (py w - py u) * (px z - px p) := by unfold cross; ring
      linarith
  have hdet : dx1 * dy2 - dy1 * dx2 = 0 := by
    by_contra hne
    let vx := (dx1 - dx2) / (dx1 * dy2 - dy1 * dx2)
    let vy := (dy1 - dy2) / (dx1 * dy2 - dy1 * dx2)
    have hc1 : dx1 * vy - dy1 * vx = -1 := by
      dsimp [vx, vy]; rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, div_eq_iff hne]; ring
    have hc2 : dx2 * vy - dy2 * vx = -1 := by
      dsimp [vx, vy]; rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, div_eq_iff hne]; ring
    let vec' := pt (-vx) (-vy)
    have hv_pos : 0 < ‖vec'‖ := norm_pos_iff.mpr fun e => by
      have ex : vx = 0 := by
        have := congrArg px e
        simp only [vec', px_pt, px_zero, neg_eq_zero] at this; exact this
      have ey : vy = 0 := by
        have := congrArg py e
        simp only [vec', py_pt, py_zero, neg_eq_zero] at this; exact this
      rw [ex, ey] at hc1; norm_num at hc1
    let t := δ / (2 * ‖vec'‖)
    have ht : 0 < t := by positivity
    let z := p + t • vec'
    have hzd : dist z p ≤ δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        show t * ‖vec'‖ = δ / 2 by dsimp [t]; have := hv_pos.ne'; field_simp]; linarith
    refine hno z hzd ⟨?_, ?_⟩
    · rw [hlin u1 w1 z z1]
      have : (px w1 - px u1) * (py z - py p) - (py w1 - py u1) * (px z - px p) =
          t * -(dx1 * vy - dy1 * vx) := by
        simp only [z, vec', dx1, dy1, px_add, py_add, px_smul, py_smul, px_pt, py_pt]; ring
      rw [this, hc1]; linarith
    · rw [hlin u2 w2 z z2]
      have : (px w2 - px u2) * (py z - py p) - (py w2 - py u2) * (px z - px p) =
          t * -(dx2 * vy - dy2 * vx) := by
        simp only [z, vec', dx2, dy2, px_add, py_add, px_smul, py_smul, px_pt, py_pt]; ring
      rw [this, hc2]; linarith
  have hn1 : 0 < dx1 ^ 2 + dy1 ^ 2 := by
    have : 0 < dist w1 u1 ^ 2 := sq_pos_of_pos (dist_pos.mpr h1.symm); rwa [dsq_eq] at this
  have hn2 : 0 < dx2 ^ 2 + dy2 ^ 2 := by
    have : 0 < dist w2 u2 ^ 2 := sq_pos_of_pos (dist_pos.mpr h2.symm); rwa [dsq_eq] at this
  let lam := (dx1 * dx2 + dy1 * dy2) / (dx1 ^ 2 + dy1 ^ 2)
  have hdx2 : dx2 = lam * dx1 := by
    dsimp [lam]; rw [div_mul_eq_mul_div, eq_div_iff hn1.ne']; linear_combination -dy1 * hdet
  have hdy2 : dy2 = lam * dy1 := by
    dsimp [lam]; rw [div_mul_eq_mul_div, eq_div_iff hn1.ne']; linear_combination dx1 * hdet
  have hscale : ∀ z, cross u2 w2 z = lam * cross u1 w1 z := fun z => by
    rw [hlin u2 w2 z z2, hlin u1 w1 z z1]; change dx2 * _ - dy2 * _ = lam * (dx1 * _ - dy1 * _)
    rw [hdx2, hdy2]; ring
  have hlam_ne : lam ≠ 0 := fun e => by simp [e] at hdx2 hdy2; simp [hdx2, hdy2] at hn2
  have hlam_neg : lam < 0 := lt_of_le_of_ne (not_lt.mp fun hpos => by
    let vec := pt (-dy1) dx1
    have hnv : 0 < ‖vec‖ := by
      have : 0 < ‖vec‖ ^ 2 := by rw [nsq_eq]; simp only [vec, px_pt, py_pt]; linarith
      exact lt_of_le_of_ne (norm_nonneg vec) fun e => by rw [← e] at this; norm_num at this
    let t := δ / (2 * ‖vec‖); have ht : 0 < t := by positivity
    let z := p + t • vec
    have hzd : dist z p ≤ δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        show t * ‖vec‖ = δ / 2 by dsimp [t]; have := hnv.ne'; field_simp]; linarith
    have hc1 : 0 < cross u1 w1 z := by
      rw [hlin u1 w1 z z1]
      have : (px w1 - px u1) * (py z - py p) - (py w1 - py u1) * (px z - px p) =
          t * (dx1 ^ 2 + dy1 ^ 2) := by
        simp only [z, vec, dx1, dy1, px_add, py_add, px_smul, py_smul, px_pt, py_pt]; ring
      rw [this]; positivity
    exact hno z hzd ⟨hc1, by rw [hscale]; exact mul_pos hpos hc1⟩) hlam_ne
  exact ⟨lam, hlam_neg, hscale⟩
private lemma st_pbd {n m : ℕ} (hn : 3 ≤ n) {v : Fin n → Plane} (hv : iCW v)
    {a b c b' c' : Fin m → Plane} (hcr : ∀ k, 0 < cross (a k) (b' k) (c' k))
    (htri_eq : ∀ k, tri (a k) (b' k) (c' k) = tri (a k) (b k) (c k))
    (hunion : (⋃ k, tri (a k) (b k) (c k)) = convexHull ℝ (Set.range v))
    (hnot_mem_sep : ∀ (K : Set Plane), IsClosed K → ∀ p, p ∉ K →
      ∃ δ > 0, ∀ q, dist q p ≤ δ → q ∉ K)
    (htri_closed : ∀ k, IsClosed (tri (a k) (b' k) (c' k)))
    (hfin_min : ∀ f : Fin m → ℝ, (∀ k, 0 < f k) → ∃ δ > 0, ∀ k, δ ≤ f k)
    (hdist_unit : ∀ (p : Plane) (ε θ : ℝ), 0 < ε → dist (p + ε • uD θ) p ≤ ε)
    (i : Fin n) :
    vA (v (cNx i) - v i) (v ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (by omega)⟩ - v i) ≤
      ∑ k : Fin m, vAn (a k) (b' k) (c' k) (v i) := by
  let P := convexHull ℝ (Set.range v)
  let prv (j : Fin n) : Fin n := ⟨(j.1 + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  have hprv_nxt : ∀ j : Fin n, cNx (prv j) = j := fun j => Fin.ext (by
    simp only [cNx, prv]; rw [Nat.mod_add_mod, show j.1 + n - 1 + 1 = j.1 + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.2])
  let p := v i; let vn := v (cNx i); let vp := v (prv i)
  have hcr_i : 0 < cross p vn vp := cw_ep hn hv i (prv i)
    (fun e => cN_ne (by omega) (prv i) (by rw [hprv_nxt]; exact e.symm))
    (fun e => by
      have := ng_c hn hv; have h1 : (i.1 + n - 1) % n = (i.1 + 1) % n := congrArg Fin.val e
      by_cases hi0 : i.1 = 0
      · simp only [hi0, zero_add] at h1
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
      · rw [show i.1 + n - 1 = (i.1 - 1) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at h1
        by_cases hi1 : i.1 + 1 < n
        · rw [Nat.mod_eq_of_lt hi1] at h1; omega
        · rw [show i.1 + 1 = n by omega, Nat.mod_self] at h1; omega)
  have hcr0 : cross 0 (vn - p) (vp - p) = cross p vn vp := by
    unfold cross; simp only [px_sub, py_sub, px_zero, py_zero]; ring
  let α := vA (vn - p) (vp - p); have ⟨hα_pos, hα_pi⟩ := vAng_pos_lt (hcr0 ▸ hcr_i.ne')
  have hun : vn - p ≠ 0 := fun e => hcr_i.ne' (by rw [← hcr0, e]; unfold cross; ring)
  obtain ⟨θ₀, hθ₀⟩ := exists_unitDir_eq hun
  have hdir_cone : ∀ θ ∈ Set.Icc θ₀ (θ₀ + α),
      0 ≤ cross p vn (p + uD θ) ∧ 0 ≤ cross vp p (p + uD θ) := fun θ hθ => by
    have hc1 : cross p vn (p + uD θ) = Real.sin (θ - θ₀) * ‖vn - p‖ := by
      have hpx : px (vn - p) = ‖vn - p‖ * Real.cos θ₀ := by
        have := congrArg px hθ₀; simp only [uD, px_pt, px_smul] at this
        have hne := (norm_pos_iff.mpr hun).ne'; field_simp at this; linarith
      have hpy : py (vn - p) = ‖vn - p‖ * Real.sin θ₀ := by
        have := congrArg py hθ₀; simp only [uD, py_pt, py_smul] at this
        have hne := (norm_pos_iff.mpr hun).ne'; field_simp at this; linarith
      unfold cross; simp only [uD, px_add, py_add, px_pt, py_pt, Real.sin_sub]
      simp only [px_sub, py_sub] at hpx hpy
      linear_combination Real.sin θ * hpx - Real.cos θ * hpy
    have hvp_dir : uD (θ₀ + α) = (1 / ‖vp - p‖) • (vp - p) := by
      have hnp : 0 < ‖vp - p‖ := norm_pos_iff.mpr fun e =>
        hcr_i.ne' (by rw [← hcr0, e]; unfold cross; ring)
      have hnn : 0 < ‖vn - p‖ := norm_pos_iff.mpr hun
      have hca : Real.cos α = @inner ℝ Plane _ (uD θ₀) ((1 / ‖vp - p‖) • (vp - p)) := by
        rw [hθ₀]; dsimp [α, vA]
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        have hcos := Real.cos_arccos (x :=
          @inner ℝ Plane _ (vn - p) (vp - p) / (‖vn - p‖ * ‖vp - p‖))
        have hlag := lagr_pt (vn - p) (vp - p)
        have hsq : (@inner ℝ Plane _ (vn - p) (vp - p)) ^ 2 ≤ (‖vn - p‖ * ‖vp - p‖) ^ 2 := by
          rw [mul_pow]; linarith [sq_nonneg (cross 0 (vn - p) (vp - p))]
        have habs : |@inner ℝ Plane _ (vn - p) (vp - p)| ≤ ‖vn - p‖ * ‖vp - p‖ :=
          (sq_le_sq₀ (abs_nonneg _) (mul_pos hnn hnp).le).mp (by rw [sq_abs]; exact hsq)
        have hlo' : -1 ≤ @inner ℝ Plane _ (vn - p) (vp - p) / (‖vn - p‖ * ‖vp - p‖) := by
          rw [le_div_iff₀ (mul_pos hnn hnp)]; linarith [(abs_le.mp habs).1]
        have hhi' : @inner ℝ Plane _ (vn - p) (vp - p) / (‖vn - p‖ * ‖vp - p‖) ≤ 1 := by
          rw [div_le_iff₀ (mul_pos hnn hnp)]; linarith [(abs_le.mp habs).2]
        rw [hcos hlo' hhi']; ring
      have hsa : Real.sin α = cross 0 (uD θ₀) ((1 / ‖vp - p‖) • (vp - p)) := by
        have hcr_pos : 0 < cross 0 (uD θ₀) ((1 / ‖vp - p‖) • (vp - p)) := by
          rw [hθ₀]; unfold cross; simp only [px_smul, py_smul, px_zero, py_zero]
          simp only [sub_zero]
          have : (1 / ‖vn - p‖ * px (vn - p)) * (1 / ‖vp - p‖ * py (vp - p)) -
              (1 / ‖vn - p‖ * py (vn - p)) * (1 / ‖vp - p‖ * px (vp - p)) =
              (1 / ‖vn - p‖) * (1 / ‖vp - p‖) * cross 0 (vn - p) (vp - p) := by
            unfold cross; simp only [px_zero, py_zero, sub_zero]; ring
          rw [this, hcr0]; positivity
        have hlag := lagr_pt (uD θ₀) ((1 / ‖vp - p‖) • (vp - p))
        rw [nm_ud, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hnp),
          one_div_mul_cancel hnp.ne', one_mul, one_pow, ← hca] at hlag
        have hs_pos : 0 ≤ Real.sin α := Real.sin_nonneg_of_mem_Icc ⟨hα_pos.le, hα_pi.le⟩
        exact (sq_eq_sq₀ hs_pos hcr_pos.le).mp (by linarith [Real.sin_sq_add_cos_sq α])
      let w := (1 / ‖vp - p‖) • (vp - p)
      have hrot_n : Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₀
      rw [inn_eq] at hca; unfold cross at hsa
      simp only [uD, px_pt, py_pt, px_zero, py_zero, sub_zero] at hca hsa; apply pt_ext
      · simp only [uD, px_pt, Real.cos_add, hca, hsa]
        calc Real.cos θ₀ * (Real.cos θ₀ * px w + Real.sin θ₀ * py w) -
              Real.sin θ₀ * (Real.cos θ₀ * py w - Real.sin θ₀ * px w)
            = (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) * px w := by ring
          _ = px w := by rw [hrot_n, one_mul]
      · simp only [uD, py_pt, Real.sin_add, hca, hsa]
        calc Real.sin θ₀ * (Real.cos θ₀ * px w + Real.sin θ₀ * py w) +
              Real.cos θ₀ * (Real.cos θ₀ * py w - Real.sin θ₀ * px w)
            = (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) * py w := by ring
          _ = py w := by rw [hrot_n, one_mul]
    have hc2 : cross vp p (p + uD θ) = Real.sin (θ₀ + α - θ) * ‖vp - p‖ := by
      have hnp : 0 < ‖vp - p‖ := norm_pos_iff.mpr fun e =>
        hcr_i.ne' (by rw [← hcr0, e]; unfold cross; ring)
      have hpx : px (vp - p) = ‖vp - p‖ * Real.cos (θ₀ + α) := by
        have h1 := congrArg px hvp_dir; simp only [uD, px_pt, px_smul, one_div] at h1
        rw [h1, mul_inv_cancel_left₀ hnp.ne']
      have hpy : py (vp - p) = ‖vp - p‖ * Real.sin (θ₀ + α) := by
        have h1 := congrArg py hvp_dir; simp only [uD, py_pt, py_smul, one_div] at h1
        rw [h1, mul_inv_cancel_left₀ hnp.ne']
      unfold cross; simp only [uD, px_add, py_add, px_pt, py_pt, Real.sin_sub]
      simp only [px_sub, py_sub] at hpx hpy
      linear_combination -Real.sin θ * hpx + Real.cos θ * hpy
    rw [hc1, hc2]
    exact ⟨mul_nonneg (Real.sin_nonneg_of_mem_Icc ⟨by linarith [hθ.1],
        by linarith [hθ.2]⟩) (norm_nonneg _),
      mul_nonneg (Real.sin_nonneg_of_mem_Icc ⟨by linarith [hθ.2],
        by linarith [hθ.1]⟩) (norm_nonneg _)⟩
  have hp_extreme : ∀ k : Fin m, p ∈ tri (a k) (b' k) (c' k) →
      p = a k ∨ p = b' k ∨ p = c' k := fun k hpk => by
    have hsubT : tri (a k) (b' k) (c' k) ⊆ P := by
      dsimp only [P]; rw [htri_eq, ← hunion]
      exact Set.subset_iUnion (fun l => tri (a l) (b l) (c l)) k
    obtain ⟨w0, w1, w2, hw0, hw1, hw2, hws, heq⟩ := (mem_tri _ _ _ p).mp hpk
    let φ (z : Plane) : ℝ := cross p vn z + cross vp p z
    have hφ_nn : ∀ z ∈ P, 0 ≤ φ z := fun z hz => add_nonneg
      ((cw_mm hn hv z).mp hz i)
      (by have := (cw_mm hn hv z).mp hz (prv i); rwa [hprv_nxt] at this)
    have hφ_eq0 : ∀ z ∈ P, φ z = 0 → z = p := fun z hz h0 => by
      have g2 : 0 ≤ cross vp p z := by
        have := (cw_mm hn hv z).mp hz (prv i); rwa [hprv_nxt] at this
      have z1 : cross p vn z = 0 := le_antisymm
        (by dsimp [φ] at h0; linarith) ((cw_mm hn hv z).mp hz i)
      have z2 : cross vp p z = 0 := by dsimp [φ] at h0; linarith
      obtain ⟨s1, t1, _, _, hst1, e1⟩ := (ccw_ee hn hv i hz).mp z1
      have : cross vp p (s1 • p + t1 • vn) = t1 * cross p vn vp := by
        rw [show s1 = 1 - t1 by linarith]
        unfold cross; simp only [px_add, py_add, px_smul, py_smul]; ring
      rw [e1, z2] at this
      have ht10 : t1 = 0 := (mul_eq_zero.mp this.symm).resolve_right hcr_i.ne'
      rw [ht10, show s1 = 1 by linarith, one_smul, zero_smul, add_zero] at e1
      exact e1.symm
    have hφ_sum : w0 * φ (a k) + w1 * φ (b' k) + w2 * φ (c' k) = 0 := by
      have hφp : φ p = 0 := by dsimp [φ]; unfold cross; ring
      have hcb : φ (w0 • a k + w1 • b' k + w2 • c' k) = φ p := congrArg φ heq.symm
      rw [hφp] at hcb; rw [← hcb]; dsimp [φ]
      rw [cr_br p vn _ _ _ w0 w1 w2 hws, cr_br vp p _ _ _ w0 w1 w2 hws]; ring
    have haP : a k ∈ P := hsubT ct0
    have hbP : b' k ∈ P := hsubT ct1
    have hcP : c' k ∈ P := hsubT ct2
    have n0 := mul_nonneg hw0 (hφ_nn _ haP); have n1 := mul_nonneg hw1 (hφ_nn _ hbP)
    have n2 := mul_nonneg hw2 (hφ_nn _ hcP)
    have hz_m : ∀ {u r : ℝ}, 0 < u → u * r = 0 → r = 0 := fun hu hr =>
      (mul_eq_zero.mp hr).resolve_left hu.ne'
    by_cases h0 : 0 < w0
    · exact Or.inl (hφ_eq0 _ haP (hz_m h0 (by linarith))).symm
    · by_cases h1 : 0 < w1
      · exact Or.inr (Or.inl (hφ_eq0 _ hbP (hz_m h1 (by linarith))).symm)
      · exact Or.inr (Or.inr (hφ_eq0 _ hcP
          (hz_m (show 0 < w2 by linarith) (by linarith))).symm)
  have hδk : ∀ k : Fin m, ∃ δ > 0, p ∉ tri (a k) (b' k) (c' k) →
      ∀ q, dist q p ≤ δ → q ∉ tri (a k) (b' k) (c' k) := fun k => by
    by_cases h : p ∈ tri (a k) (b' k) (c' k)
    · exact ⟨1, one_pos, fun hn => False.elim (hn h)⟩
    · obtain ⟨δ, hδ, hs⟩ := hnot_mem_sep _ (htri_closed k) p h
      exact ⟨δ, hδ, fun _ => hs⟩
  choose δf hδf_pos hδf using hδk
  obtain ⟨δ0, hδ0, hδ0_le⟩ := hfin_min δf hδf_pos
  have hd_np : 0 < dist vn vp := dist_pos.mpr fun e => hcr_i.ne' (by rw [e]; unfold cross; ring)
  let ε := min δ0 (cross p vn vp / (2 * dist vn vp))
  have hε : 0 < ε := lt_min hδ0 (by positivity)
  have := arc_cover_ge (a := a) (b := b') (c := c') hcr
    (p := p) (θ₀ := θ₀) (θ₁ := θ₀ + α)
    (by linarith) (by linarith) ⟨ε, hε, fun θ hθ => by
      let q := p + ε • uD θ
      have hq_tri : q ∈ tri p vn vp := by
        rw [mt_pos hcr_i]
        obtain ⟨c1, c2⟩ := hdir_cone θ hθ
        have s1 : cross p vn q = ε * cross p vn (p + uD θ) := by
          dsimp [q]; unfold cross; simp only [px_add, py_add, px_smul, py_smul]; ring
        have s2 : cross vp p q = ε * cross vp p (p + uD θ) := by
          dsimp [q]; unfold cross; simp only [px_add, py_add, px_smul, py_smul]; ring
        have b0 := (abs_le.mp (abs_cr vn vp q p)).1
        have hqp : dist q p ≤ cross p vn vp / (2 * dist vn vp) :=
          (hdist_unit p ε θ hε).trans (min_le_right _ _)
        have hmul : dist vn vp * dist q p ≤ cross p vn vp / 2 := by
          have := (le_div_iff₀ (mul_pos two_pos hd_np)).mp hqp; linarith
        rw [cr_cyc p vn vp] at b0
        exact ⟨by linarith, by rw [s2]; exact mul_nonneg hε.le c2,
          by rw [s1]; exact mul_nonneg hε.le c1⟩
      have hqP : q ∈ P := convexHull_mono (by
        intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl <;> exact ⟨_, rfl⟩) hq_tri
      dsimp only [P] at hqP; rw [← hunion] at hqP
      obtain ⟨k, hqk⟩ := Set.mem_iUnion.mp hqP; rw [← htri_eq k] at hqk
      have hpk : p ∈ tri (a k) (b' k) (c' k) := by
        by_contra hnot
        exact hδf k hnot q ((hdist_unit p ε θ hε).trans ((min_le_left _ _).trans (hδ0_le k))) hqk
      exact ⟨k, hp_extreme k hpk, hqk⟩⟩
  linarith
private lemma st_lb {n m : ℕ} (hn : 3 ≤ n) {v : Fin n → Plane}
    (hv : iCW v) (a b c : Fin m → Plane) (hnd : ∀ k, cross (a k) (b k) (c k) ≠ 0)
    (hpw : Pairwise (fun k l =>
      Disjoint (interior (tri (a k) (b k) (c k))) (interior (tri (a l) (b l) (c l)))))
    (hunion : (⋃ k, tri (a k) (b k) (c k)) = convexHull ℝ (Set.range v))
    (S : Finset Plane)
    (hS : ∀ s ∈ S, s ∉ Set.range v ∧ ∃ k : Fin m, s = a k ∨ s = b k ∨ s = c k) :
    n - 2 + S.card ≤ m := by
  classical
  let P := convexHull ℝ (Set.range v)
  let b' (k : Fin m) : Plane :=
    @ite _ (0 < cross (a k) (b k) (c k)) (Classical.propDecidable _) (b k) (c k)
  let c' (k : Fin m) : Plane :=
    @ite _ (0 < cross (a k) (b k) (c k)) (Classical.propDecidable _) (c k) (b k)
  have hcr : ∀ k, 0 < cross (a k) (b' k) (c' k) := fun k => by
    by_cases h : 0 < cross (a k) (b k) (c k)
    · simp [b', c', if_pos h, h]
    · simp only [b', c', if_neg h]; rw [cs12]
      linarith [lt_of_le_of_ne (not_lt.mp h) (hnd k)]
  have htri_eq : ∀ k, tri (a k) (b' k) (c' k) = tri (a k) (b k) (c k) := fun k => by
    by_cases h : 0 < cross (a k) (b k) (c k)
    · simp [b', c', if_pos h]
    · simp [b', c', if_neg h, tri_p12]
  have hvert_iff : ∀ k p, (p = a k ∨ p = b' k ∨ p = c' k) ↔ (p = a k ∨ p = b k ∨ p = c k) :=
    fun k p => by
      by_cases h : 0 < cross (a k) (b k) (c k) <;> simp [b', c', h, or_comm]
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    have : v ⟨0, by omega⟩ ∈ (⋃ k : Fin 0, tri (a k) (b k) (c k)) :=
      hunion.symm ▸ subset_convexHull ℝ _ ⟨_, rfl⟩
    simp at this
  have hnot_mem_sep : ∀ (K : Set Plane), IsClosed K → ∀ p, p ∉ K →
      ∃ δ > 0, ∀ q, dist q p ≤ δ → q ∉ K := fun K hK p hp => by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl p hp
    exact ⟨ε / 2, half_pos hε, fun q hq => hball (by rw [Metric.mem_ball]; linarith)⟩
  have htri_closed : ∀ k : Fin m, IsClosed (tri (a k) (b' k) (c' k)) := fun k => by
    have h1 := hcr k
    have heq : tri (a k) (b' k) (c' k) =
        {p | 0 ≤ cross (b' k) (c' k) p} ∩
        ({p | 0 ≤ cross (c' k) (a k) p} ∩ {p | 0 ≤ cross (a k) (b' k) p}) := by
      ext p; exact mt_pos h1 p
    rw [heq]
    exact (isClosed_le continuous_const (ct_cr _ _)).inter
      ((isClosed_le continuous_const (ct_cr _ _)).inter
        (isClosed_le continuous_const (ct_cr _ _)))
  have hopen_edge : ∀ k : Fin m, ∀ p ∈ tri (a k) (b' k) (c' k),
      p ∉ interior (tri (a k) (b' k) (c' k)) →
      ¬ (p = a k ∨ p = b' k ∨ p = c' k) →
      ∃ u w : Plane, u ≠ w ∧ cross u w p = 0 ∧
        (∀ q ∈ tri (a k) (b' k) (c' k), 0 ≤ cross u w q) ∧
        ∃ δ > 0, ∀ q, dist q p ≤ δ → 0 < cross u w q →
          q ∈ interior (tri (a k) (b' k) (c' k)) := by
    intro k p hp hnint hnvert
    have hck := hcr k; have ⟨g1, g2, g3⟩ := (mt_pos hck p).mp hp
    have hnot_all : ¬ (0 < cross (b' k) (c' k) p ∧ 0 < cross (c' k) (a k) p ∧
        0 < cross (a k) (b' k) p) := fun h => hnint ((it_pos hck).symm ▸ h)
    have hmk : ∀ q r s : Plane, 0 < cross q r s → cross q r p = 0 →
        0 < cross r s p → 0 < cross s q p →
        ∃ δ > 0, ∀ z, dist z p ≤ δ → 0 < cross q r z → z ∈ interior (tri q r s) := by
      intro q r s hqrs _ hrsp hsqp
      have drs : 0 < dist r s := dist_pos.mpr fun e => hqrs.ne' (by rw [e]; unfold cross; ring)
      have dsq : 0 < dist s q := dist_pos.mpr fun e => hqrs.ne' (by rw [e]; unfold cross; ring)
      let δ := min (cross r s p / (2 * dist r s)) (cross s q p / (2 * dist s q))
      refine ⟨δ, lt_min (by positivity) (by positivity), fun z hz hpos => ?_⟩
      rw [it_pos hqrs]
      have b1 := (abs_le.mp (abs_cr r s z p)).1
      have b2 := (abs_le.mp (abs_cr s q z p)).1
      have h1 : dist r s * dist z p ≤ cross r s p / 2 := by
        have : dist z p ≤ cross r s p / (2 * dist r s) := hz.trans (min_le_left _ _)
        have := (le_div_iff₀ (mul_pos two_pos drs)).mp this; linarith
      have h2 : dist s q * dist z p ≤ cross s q p / 2 := by
        have : dist z p ≤ cross s q p / (2 * dist s q) := hz.trans (min_le_right _ _)
        have := (le_div_iff₀ (mul_pos two_pos dsq)).mp this; linarith
      exact ⟨by linarith, by linarith, hpos⟩
    have hsum_cr := (bary_id hck.ne' p).2
    have htwo0 : ∀ q r s : Plane, cross q r s ≠ 0 →
        cross r s p = 0 → cross s q p = 0 → p = s := fun q r s hqrs z1 z2 => by
      obtain ⟨hs, heq⟩ := bary_id hqrs p
      simp only [z1, z2, zero_div, zero_add, zero_smul] at hs heq
      rw [hs, one_smul] at heq; exact heq
    by_cases z1 : cross (b' k) (c' k) p = 0
    · have p2 : 0 < cross (c' k) (a k) p := lt_of_le_of_ne g2 fun e =>
        hnvert (Or.inr (Or.inr (htwo0 _ _ _ hck.ne' z1 e.symm)))
      have p3 : 0 < cross (a k) (b' k) p := lt_of_le_of_ne g3 fun e =>
        hnvert (Or.inr (Or.inl (htwo0 (c' k) (a k) (b' k) (by rw [← cr_cyc]; exact hck.ne') e.symm
          z1)))
      obtain ⟨δ, hδ, hsub⟩ := hmk (b' k) (c' k) (a k) (by rwa [cr_cyc]) z1 p2 p3
      exact ⟨b' k, c' k, fun e => hck.ne' (by rw [e]; unfold cross; ring), z1,
        fun q hq => ((mt_pos hck q).mp hq).1,
        δ, hδ, fun q hq hp' => by rw [← tr_cy]; exact hsub q hq hp'⟩
    · have p1 : 0 < cross (b' k) (c' k) p := lt_of_le_of_ne g1 (Ne.symm z1)
      by_cases z2 : cross (c' k) (a k) p = 0
      · have p3 : 0 < cross (a k) (b' k) p := lt_of_le_of_ne g3 fun e =>
          hnvert (Or.inl (htwo0 (b' k) (c' k) (a k) (by rw [cr_cyc]; exact hck.ne') z2 e.symm))
        obtain ⟨δ, hδ, hsub⟩ := hmk (c' k) (a k) (b' k) (by rwa [← cr_cyc]) z2 p3 p1
        exact ⟨c' k, a k, fun e => hck.ne' (by rw [e]; unfold cross; ring), z2,
          fun q hq => ((mt_pos hck q).mp hq).2.1,
          δ, hδ, fun q hq hp' => by rw [tr_cy]; exact hsub q hq hp'⟩
      · have p2 : 0 < cross (c' k) (a k) p := lt_of_le_of_ne g2 (Ne.symm z2)
        have z3 : cross (a k) (b' k) p = 0 :=
          le_antisymm (not_lt.mp fun p3 => hnot_all ⟨p1, p2, p3⟩) g3
        obtain ⟨δ, hδ, hsub⟩ := hmk (a k) (b' k) (c' k) hck z3 p1 p2
        exact ⟨a k, b' k, fun e => hck.ne' (by rw [e]; unfold cross; ring), z3,
          fun q hq => ((mt_pos hck q).mp hq).2.2, δ, hδ, hsub⟩
  have hfin_min : ∀ f : Fin m → ℝ, (∀ k, 0 < f k) → ∃ δ > 0, ∀ k, δ ≤ f k := fun f hf => by
    obtain ⟨k0, _, hmin⟩ := (Finset.univ : Finset (Fin m)).exists_min_image f
      ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    exact ⟨f k0, hf k0, fun k => hmin k (Finset.mem_univ k)⟩
  have hvert_int_near : ∀ k : Fin m, ∀ p, (p = a k ∨ p = b' k ∨ p = c' k) →
      ∀ δ > 0, ∃ q ∈ interior (tri (a k) (b' k) (c' k)), dist q p < δ := by
    intro k p hvp δ hδ
    obtain ⟨o, ho⟩ := int_tri_ne (hcr k).ne'
    have hpT : p ∈ tri (a k) (b' k) (c' k) := by
      rcases hvp with rfl | rfl | rfl; · exact ct0
      · exact ct1
      · exact ct2
    by_cases hop : o = p
    · exact ⟨o, ho, by simp [hop, hδ]⟩
    · have hd : 0 < dist o p := dist_pos.mpr hop
      let t := min (1 / 2) (δ / (2 * dist o p))
      have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
      have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num); let q := (1 - t) • p + t • o
      have hq_int : q ∈ interior (tri (a k) (b' k) (c' k)) := by
        rw [it_pos (hcr k)] at ho ⊢
        have ⟨p1, p2, p3⟩ := (mt_pos (hcr k) p).mp hpT
        have haff := fun u w => cr_aff u w p o t
        have h1t : 0 ≤ 1 - t := by linarith
        exact ⟨by rw [haff]; linarith [mul_nonneg h1t p1, mul_pos ht0 ho.1],
          by rw [haff]; linarith [mul_nonneg h1t p2, mul_pos ht0 ho.2.1],
          by rw [haff]; linarith [mul_nonneg h1t p3, mul_pos ht0 ho.2.2]⟩
      have hqd : dist q p < δ := by
        rw [dist_eq_norm, show q - p = t • (o - p) by dsimp [q]; module,
          norm_smul, Real.norm_eq_abs, abs_of_pos ht0, ← dist_eq_norm]
        have : t * dist o p ≤ δ / 2 := by
          have := (le_div_iff₀ (mul_pos two_pos hd)).mp (min_le_right (1 / 2) (δ / (2 * dist o p)))
          change t * (2 * dist o p) ≤ δ at this; linarith
        linarith
      exact ⟨q, hq_int, hqd⟩
  have hdisj' : ∀ k l : Fin m, k ≠ l →
      Disjoint (interior (tri (a k) (b' k) (c' k))) (interior (tri (a l) (b' l) (c' l))) :=
    fun k l hne => by rw [htri_eq, htri_eq]; exact hpw hne
  have hdist_unit : ∀ (p : Plane) (ε θ : ℝ), 0 < ε → dist (p + ε • uD θ) p ≤ ε :=
    fun p ε θ hε => by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε,
        nm_ud, mul_one]
  let prv (i : Fin n) : Fin n := ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  have hprv_nxt : ∀ i : Fin n, cNx (prv i) = i := fun i => Fin.ext (by
    dsimp [cNx, prv]
    rw [Nat.mod_add_mod, show i.1 + n - 1 + 1 = i.1 + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.2])
  have hpoly_bound : ∀ i : Fin n,
      vA (v (cNx i) - v i) (v (prv i) - v i) ≤
        ∑ k : Fin m, vAn (a k) (b' k) (c' k) (v i) :=
    st_pbd hn hv hcr htri_eq hunion hnot_mem_sep htri_closed hfin_min hdist_unit
  have hsteiner_bound : ∀ p ∈ S,
      Real.pi ≤ ∑ k : Fin m, vAn (a k) (b' k) (c' k) p := by
    intro p hpS
    obtain ⟨hp_notV, k0, hpk0'⟩ := hS p hpS
    have hpk0 : p = a k0 ∨ p = b' k0 ∨ p = c' k0 := (hvert_iff k0 p).mpr hpk0'
    have hpP : p ∈ P := by
      dsimp only [P]; rw [← hunion]; refine Set.mem_iUnion.mpr ⟨k0, ?_⟩; rw [← htri_eq k0]
      rcases hpk0 with rfl | rfl | rfl; · exact ct0
      · exact ct1
      · exact ct2
    have hno_int : ∀ k : Fin m, p ∉ interior (tri (a k) (b' k) (c' k)) := fun k hpin => by
      have hne : k ≠ k0 := fun e => by
        subst e; rw [it_pos (hcr k)] at hpin
        rcases hpk0 with rfl | rfl | rfl
        · have : cross (a k) (b' k) (a k) = 0 := cz1 _ _
          linarith [hpin.2.2]
        · have : cross (a k) (b' k) (b' k) = 0 := cz2 _ _
          linarith [hpin.2.2]
        · have : cross (b' k) (c' k) (c' k) = 0 := cz2 _ _
          linarith [hpin.1]
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hpin
      obtain ⟨q, hq0, hqd⟩ := hvert_int_near k0 p hpk0 δ hδ
      exact Set.disjoint_left.mp (hdisj' k k0 hne) (hball hqd) hq0
    have hδk : ∀ k : Fin m, ∃ δ > 0, p ∉ tri (a k) (b' k) (c' k) →
        ∀ q, dist q p ≤ δ → q ∉ tri (a k) (b' k) (c' k) := fun k => by
      by_cases h : p ∈ tri (a k) (b' k) (c' k)
      · exact ⟨1, one_pos, fun hn => False.elim (hn h)⟩
      · obtain ⟨δ, hδ, hs⟩ := hnot_mem_sep _ (htri_closed k) p h
        exact ⟨δ, hδ, fun _ => hs⟩
    choose δf hδf_pos hδf using hδk
    obtain ⟨δ0, hδ0, hδ0_le⟩ := hfin_min δf hδf_pos
    by_cases hp_int : p ∈ interior P
    · obtain ⟨δP, hδP, hballP⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_int
      let IsEdge (k : Fin m) : Prop :=
        p ∈ tri (a k) (b' k) (c' k) ∧ ¬ (p = a k ∨ p = b' k ∨ p = c' k)
      by_cases hex_e : ∃ k1 : Fin m, IsEdge k1
      · obtain ⟨k1, hpk1, hnvk1⟩ := hex_e
        obtain ⟨u1, w1, huw1, hz1, hge1, δ1, hδ1, hint1⟩ := hopen_edge k1 p hpk1 (hno_int k1) hnvk1
        have huniq_e : ∀ k2 : Fin m, IsEdge k2 → k2 = k1 := fun k2 ⟨hpk2, hnvk2⟩ => by
          by_contra hne
          obtain ⟨u2, w2, huw2, hz2, _, δ2, hδ2, hint2⟩ := hopen_edge k2 p hpk2 (hno_int k2) hnvk2
          obtain ⟨lam, hlam, hsc⟩ := st_disj u1 w1 u2 w2 p huw1 huw2 hz1 hz2
            ⟨min δ1 δ2, lt_min hδ1 hδ2,
              fun q hq ⟨c1, c2⟩ => Set.disjoint_left.mp (hdisj' k1 k2 (Ne.symm hne))
                (hint1 q (hq.trans (min_le_left _ _)) c1)
                (hint2 q (hq.trans (min_le_right _ _)) c2)⟩
          have hopp : ∀ q, 0 < cross u1 w1 q → cross u2 w2 q < 0 := fun q h => by
            rw [hsc]; exact mul_neg_of_neg_of_pos hlam h
          have hopp2 : ∀ q, cross u1 w1 q < 0 → 0 < cross u2 w2 q := fun q h => by
            rw [hsc]; exact mul_pos_of_neg_of_neg hlam h
          obtain ⟨q, hq0, hqd⟩ := hvert_int_near k0 p hpk0 (min δ1 δ2) (lt_min hδ1 hδ2)
          obtain ⟨η, hη, hbq⟩ := Metric.isOpen_iff.mp isOpen_interior q hq0
          let η' := min (η / 2) ((min δ1 δ2 - dist q p) / 2)
          have hη' : 0 < η' := lt_min (half_pos hη) (by linarith)
          have hex_q' : ∃ q' ∈ interior (tri (a k0) (b' k0) (c' k0)),
              dist q' p ≤ min δ1 δ2 ∧ cross u1 w1 q' ≠ 0 := by
            by_cases hcq : cross u1 w1 q ≠ 0
            · exact ⟨q, hq0, hqd.le, hcq⟩
            · have hd1 : 0 < dist u1 w1 := dist_pos.mpr huw1
              let s := η' / dist u1 w1; let q' := q + s • pt (-(py w1 - py u1)) (px w1 - px u1)
              have hdqq : dist q' q = η' := by
                have hsq : dist q' q ^ 2 = η' ^ 2 := by
                  rw [dsq_eq]; simp only [q', px_add, py_add, px_smul, py_smul, px_pt, py_pt]
                  have h1 : (px w1 - px u1) ^ 2 + (py w1 - py u1) ^ 2 = dist u1 w1 ^ 2 := by
                    rw [dsq_eq]; ring
                  have := hd1.ne'
                  calc (q.ofLp 0 + s * -(py w1 - py u1) - px q) ^ 2 +
                        (q.ofLp 1 + s * (px w1 - px u1) - py q) ^ 2
                      = s ^ 2 * dist u1 w1 ^ 2 := by rw [← h1]; unfold px py; ring
                    _ = η' ^ 2 := by dsimp [s]; field_simp
                exact (sq_eq_sq₀ dist_nonneg hη'.le).mp hsq
              have hη'_le1 : η' ≤ η / 2 := min_le_left _ _
              refine ⟨q', hbq (by rw [Metric.mem_ball, hdqq]; linarith), ?_, ?_⟩
              · have := dist_triangle q' q p
                linarith [min_le_right (η / 2) ((min δ1 δ2 - dist q p) / 2)]
              · have h1 : (px w1 - px u1) ^ 2 + (py w1 - py u1) ^ 2 = dist u1 w1 ^ 2 := by
                  rw [dsq_eq]; ring
                have hcq0 : cross u1 w1 q = 0 := not_ne_iff.mp hcq
                have : cross u1 w1 q' = η' * dist u1 w1 := by
                  have := hd1.ne'
                  calc cross u1 w1 q' = cross u1 w1 q + s * dist u1 w1 ^ 2 := by
                        rw [← h1]; simp only [q', cross, px_add, py_add, px_smul, py_smul, px_pt,
                          py_pt]; ring
                    _ = η' * dist u1 w1 := by rw [hcq0, zero_add]; dsimp [s]; field_simp
                rw [this]; exact (mul_pos hη' hd1).ne'
          obtain ⟨q', hq'0, hq'd, hq'ne⟩ := hex_q'
          have hk0_ne1 : k0 ≠ k1 := fun e => hnvk1 (e ▸ hpk0)
          have hk0_ne2 : k0 ≠ k2 := fun e => hnvk2 (e ▸ hpk0)
          rcases lt_or_gt_of_ne hq'ne with hlt | hgt
          · exact Set.disjoint_left.mp (hdisj' k0 k2 hk0_ne2) hq'0
              (hint2 q' (hq'd.trans (min_le_right _ _)) (hopp2 q' hlt))
          · exact Set.disjoint_left.mp (hdisj' k0 k1 hk0_ne1) hq'0
              (hint1 q' (hq'd.trans (min_le_left _ _)) hgt)
        obtain ⟨θ₀, hθ₀⟩ := st_half w1 u1 p huw1.symm (by rw [cs01, hz1, neg_zero])
        let ε := min δ0 (δP / 2); have hε : 0 < ε := lt_min hδ0 (half_pos hδP)
        have hopen_cov : ∀ θ, θ₀ < θ → θ < θ₀ + Real.pi →
            ∃ k : Fin m, (p = a k ∨ p = b' k ∨ p = c' k) ∧
              p + ε • uD θ ∈ tri (a k) (b' k) (c' k) := fun θ g1 g2 => by
          let q := p + ε • uD θ; have hqp : dist q p ≤ ε := hdist_unit p ε θ hε
          have hqP : q ∈ P := interior_subset (hballP (by
            rw [Metric.mem_ball]; linarith [min_le_right δ0 (δP / 2)]))
          dsimp only [P] at hqP; rw [← hunion] at hqP
          obtain ⟨k, hqk⟩ := Set.mem_iUnion.mp hqP; rw [← htri_eq k] at hqk
          have hpk : p ∈ tri (a k) (b' k) (c' k) := by
            by_contra hnot
            exact hδf k hnot q (hqp.trans ((min_le_left _ _).trans (hδ0_le k))) hqk
          have hkn1 : k ≠ k1 := fun e => by
            subst e
            have hpos := (hθ₀ ε hε θ ⟨g1.le, g2.le⟩).2 g1 g2
            rw [cs01] at hpos; linarith [hge1 q hqk]
          have hvk : p = a k ∨ p = b' k ∨ p = c' k := by
            by_contra hnv; exact hkn1 (huniq_e k ⟨hpk, hnv⟩)
          exact ⟨k, hvk, hqk⟩
        refine le_of_forall_pos_le_add fun η hη => ?_
        let δ := min (η / 3) (Real.pi / 4)
        have hδ : 0 < δ := lt_min (by linarith) (by linarith [Real.pi_pos])
        have hle := arc_cover_ge (a := a) (b := b') (c := c') hcr (p := p)
          (θ₀ := θ₀ + δ) (θ₁ := θ₀ + Real.pi - δ)
          (by linarith [Real.pi_pos, show δ ≤ Real.pi / 4 from min_le_right _ _])
          (by linarith)
          ⟨ε, hε, fun θ hθ => hopen_cov θ (by linarith [hθ.1]) (by linarith [hθ.2])⟩
        linarith [min_le_left (η / 3) (Real.pi / 4)]
      · -- No `k` satisfies `IsEdge k`: EVERY `k` with `p ∈ T k` has `p` as a vertex!
        let ε := min δ0 (δP / 2); have hε : 0 < ε := lt_min hδ0 (half_pos hδP)
        have := arc_cover_ge (a := a) (b := b') (c := c') hcr
          (p := p) (θ₀ := 0) (θ₁ := Real.pi)
          (by linarith [Real.pi_pos]) (by linarith) ⟨ε, hε, fun θ _ => by
            let q := p + ε • uD θ; have hqp : dist q p ≤ ε := hdist_unit p ε θ hε
            have hqP : q ∈ P := interior_subset (hballP (by
              rw [Metric.mem_ball]; linarith [min_le_right δ0 (δP / 2)]))
            dsimp only [P] at hqP; rw [← hunion] at hqP
            obtain ⟨k, hqk⟩ := Set.mem_iUnion.mp hqP; rw [← htri_eq k] at hqk
            have hpk : p ∈ tri (a k) (b' k) (c' k) := by
              by_contra hnot
              exact hδf k hnot q (hqp.trans ((min_le_left _ _).trans (hδ0_le k))) hqk
            exact ⟨k, not_not.mp fun hnv => hex_e ⟨k, hpk, hnv⟩, hqk⟩⟩
        simpa using this
    · -- Boundary Steiner point: `p` lies on a unique open edge `(v i, v (cNx i))` of `P`.
      have hex_i : ∃ i : Fin n, cross (v i) (v (cNx i)) p = 0 := by
        by_contra hall
        refine hp_int (by
          rw [ccw_int_eq hn hv]; intro i
          exact lt_of_le_of_ne ((cw_mm hn hv p).mp hpP i) (Ne.symm fun h => hall ⟨i, h⟩))
      obtain ⟨i, hpi0⟩ := hex_i
      have hpos_oth : ∀ j : Fin n, j ≠ i → 0 < cross (v j) (v (cNx j)) p := by
        intro j hji
        refine lt_of_le_of_ne ((cw_mm hn hv p).mp hpP j) (Ne.symm fun hpj0 => ?_)
        obtain ⟨s, t, hs, ht, hst, heq⟩ := (ccw_ee hn hv i hpP).mp hpi0
        have hs_pos : 0 < s := lt_of_le_of_ne hs fun e => by
          rw [← e, show t = 1 by linarith, zero_smul, one_smul, zero_add] at heq
          exact hp_notV ⟨_, heq⟩
        have ht_pos : 0 < t := lt_of_le_of_ne ht fun e => by
          rw [← e, show s = 1 by linarith, one_smul, zero_smul, add_zero] at heq
          exact hp_notV ⟨i, heq⟩
        have hexp : s * cross (v j) (v (cNx j)) (v i) +
            t * cross (v j) (v (cNx j)) (v (cNx i)) = 0 := by
          rw [← hpj0, ← heq, show t = 1 - s by linarith]
          unfold cross; simp only [px_add, py_add, px_smul, py_smul]; ring
        have g1 := (cw_mm hn hv (v i)).mp (subset_convexHull ℝ _ ⟨i, rfl⟩) j
        have g2 := (cw_mm hn hv (v (cNx i))).mp
          (subset_convexHull ℝ _ ⟨cNx i, rfl⟩) j
        have hij_nxt : i = cNx j := by
          by_contra hne
          linarith [mul_pos hs_pos (cw_ep hn hv j i hji.symm hne), mul_nonneg ht g2]
        have hnj : cNx i = j := by
          by_contra hne
          linarith [mul_nonneg hs g1, mul_pos ht_pos (cw_ep hn hv j (cNx i) hne
            (by rw [← hij_nxt]; exact cN_ne (by omega) i))]
        have c1 : (j.1 + 1) % n = i.1 := (congrArg Fin.val hij_nxt).symm
        have c2 : (i.1 + 1) % n = j.1 := congrArg Fin.val hnj
        have c3 : (j.1 + 2) % n = j.1 := by
          rw [show j.1 + 2 = (j.1 + 1) + 1 by omega, ← Nat.mod_add_mod, c1, c2]
        by_cases hc : j.1 + 2 < n
        · rw [Nat.mod_eq_of_lt hc] at c3; omega
        · rw [← Nat.add_sub_cancel' (show n ≤ j.1 + 2 by omega), Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)] at c3
          omega
      have hδj : ∀ j : Fin n, ∃ δ > 0, j ≠ i →
          ∀ q, dist q p ≤ δ → 0 < cross (v j) (v (cNx j)) q := fun j => by
        by_cases hji : j = i
        · exact ⟨1, one_pos, fun hn => False.elim (hn hji)⟩
        · have hpos := hpos_oth j hji
          have hdj : 0 < dist (v j) (v (cNx j)) := dist_pos.mpr fun e =>
            cN_ne (by omega) j (cw_ij hn hv e.symm)
          refine ⟨cross (v j) (v (cNx j)) p /
              (2 * dist (v j) (v (cNx j))), by positivity, fun _ q hq => ?_⟩
          have b0 := (abs_le.mp (abs_cr (v j) (v (cNx j)) q p)).1
          have := (le_div_iff₀ (mul_pos two_pos hdj)).mp hq; linarith
      choose δg hδg_pos hδg using hδj
      obtain ⟨j0, _, hminj⟩ := (Finset.univ : Finset (Fin n)).exists_min_image δg
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      let δP := δg j0; have hδP : 0 < δP := hδg_pos j0
      have hhalf_in_P : ∀ q, dist q p ≤ δP → 0 ≤ cross (v i) (v (cNx i)) q →
          q ∈ P := fun q hq hge =>
        (cw_mm hn hv q).mpr fun j => by
          by_cases hji : j = i
          · subst hji; exact hge
          · exact (hδg j hji q (hq.trans (hminj j (Finset.mem_univ j)))).le
      have hno_edge : ∀ k : Fin m, p ∈ tri (a k) (b' k) (c' k) →
          p = a k ∨ p = b' k ∨ p = c' k := fun k hpk => by
        by_contra hnv
        obtain ⟨uk, wk, huwk, hzk, _, δk, hδk', hintk⟩ := hopen_edge k p hpk (hno_int k) hnv
        have hsubT : tri (a k) (b' k) (c' k) ⊆ P := by
          dsimp only [P]; rw [htri_eq, ← hunion]
          exact Set.subset_iUnion (fun l => tri (a l) (b l) (c l)) k
        have hvi_ne : v i ≠ v (cNx i) := fun e =>
          cN_ne (by omega) i (cw_ij hn hv e.symm)
        obtain ⟨lam, hlam, hsc⟩ := st_disj uk wk (v (cNx i)) (v i) p huwk hvi_ne.symm
          hzk (by rw [cs01, hpi0, neg_zero]) ⟨δk, hδk', fun q hq ⟨c1, c2⟩ => by
            have hqP : q ∈ P := hsubT (interior_subset (hintk q hq c1))
            have := (cw_mm hn hv q).mp hqP i
            rw [cs01] at c2; linarith⟩
        have hsame : ∀ q, 0 < cross (v i) (v (cNx i)) q → 0 < cross uk wk q :=
          fun q hpos => pos_of_mul_neg_right (by rw [← hsc, cs01]; linarith) hlam.le
        obtain ⟨q, hq0, hqd⟩ := hvert_int_near k0 p hpk0 δk hδk'
        have hq_intP : q ∈ interior P := interior_mono (by
          dsimp only [P]; rw [htri_eq, ← hunion]
          exact Set.subset_iUnion (fun l => tri (a l) (b l) (c l)) k0) hq0
        have hq_pos : 0 < cross (v i) (v (cNx i)) q := by
          rw [ccw_int_eq hn hv] at hq_intP; exact hq_intP i
        exact Set.disjoint_left.mp (hdisj' k0 k fun e => hnv (e ▸ hpk0)) hq0
          (hintk q hqd.le (hsame q hq_pos))
      have hvi_ne : v i ≠ v (cNx i) := fun e =>
        cN_ne (by omega) i (cw_ij hn hv e.symm)
      obtain ⟨θ₀, hθ₀⟩ := st_half (v i) (v (cNx i)) p hvi_ne hpi0; let ε := min δ0 δP
      have hε : 0 < ε := lt_min hδ0 hδP
      have := arc_cover_ge (a := a) (b := b') (c := c') hcr
        (p := p) (θ₀ := θ₀) (θ₁ := θ₀ + Real.pi)
        (by linarith [Real.pi_pos]) (by linarith) ⟨ε, hε, fun θ hθ => by
          let q := p + ε • uD θ; have hqp : dist q p ≤ ε := hdist_unit p ε θ hε
          have hqP : q ∈ P := hhalf_in_P q (hqp.trans (min_le_right _ _)) (hθ₀ ε hε θ hθ).1
          dsimp only [P] at hqP; rw [← hunion] at hqP
          obtain ⟨k, hqk⟩ := Set.mem_iUnion.mp hqP; rw [← htri_eq k] at hqk
          have hpk : p ∈ tri (a k) (b' k) (c' k) := by
            by_contra hnot
            exact hδf k hnot q (hqp.trans ((min_le_left _ _).trans (hδ0_le k))) hqk
          exact ⟨k, hno_edge k hpk, hqk⟩⟩
      linarith
  let Vp : Finset Plane := Finset.univ.image v
  have hdisj_VS : Disjoint Vp S := Finset.disjoint_left.mpr fun p hpV hpS =>
    (hS p hpS).1 (by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hpV; exact ⟨j, rfl⟩)
  have hper_tri : ∀ k : Fin m,
      ∑ p ∈ Vp ∪ S, vAn (a k) (b' k) (c' k) p ≤ Real.pi := fun k => by
    have hab : a k ≠ b' k := fun e => (hcr k).ne' (by rw [e]; unfold cross; ring)
    have hac : a k ≠ c' k := fun e => (hcr k).ne' (by rw [e]; unfold cross; ring)
    have hbc : b' k ≠ c' k := fun e => (hcr k).ne' (by rw [e]; unfold cross; ring)
    let Tk : Finset Plane := {a k, b' k, c' k}
    have hnn : ∀ p, 0 ≤ vAn (a k) (b' k) (c' k) p := fun p => by
      dsimp [vAn]; split_ifs <;> first | exact (ang_bds _ _).1 | exact le_rfl
    have hvan : ∀ p, p ∉ Tk → vAn (a k) (b' k) (c' k) p = 0 := fun p hp => by
      simp only [Tk, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      simp [vAn, hp.1, hp.2.1, hp.2.2]
    calc ∑ p ∈ Vp ∪ S, vAn (a k) (b' k) (c' k) p
        ≤ ∑ p ∈ (Vp ∪ S) ∪ Tk, vAn (a k) (b' k) (c' k) p :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun p _ _ => hnn p)
      _ = ∑ p ∈ Tk, vAn (a k) (b' k) (c' k) p :=
          (Finset.sum_subset Finset.subset_union_right fun p _ hp => hvan p hp).symm
      _ = Real.pi := by
          rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
            Finset.sum_singleton]
          simp only [vAn, ↓reduceIte, if_neg hab.symm, if_neg hac.symm, if_neg hbc.symm]
          have hts := tri_ang_sum (hcr k).ne'; linarith
  have htot : ((n - 2 + S.card : ℕ) : ℝ) * Real.pi ≤ (m : ℝ) * Real.pi := by
    have hVp_sum : ((n - 2 : ℕ) : ℝ) * Real.pi ≤
        ∑ p ∈ Vp, ∑ k : Fin m, vAn (a k) (b' k) (c' k) p := by
      rw [Finset.sum_image fun i _ j _ hij => cw_ij hn hv hij, ← ccw_ang_sum hn hv]
      exact Finset.sum_le_sum fun i _ => hpoly_bound i
    have hS_sum : (S.card : ℝ) * Real.pi ≤
        ∑ p ∈ S, ∑ k : Fin m, vAn (a k) (b' k) (c' k) p := by
      calc (S.card : ℝ) * Real.pi = ∑ _ ∈ S, Real.pi := by simp [Finset.sum_const]
        _ ≤ ∑ p ∈ S, ∑ k : Fin m, vAn (a k) (b' k) (c' k) p :=
          Finset.sum_le_sum fun p hp => hsteiner_bound p hp
    calc ((n - 2 + S.card : ℕ) : ℝ) * Real.pi
        = ((n - 2 : ℕ) : ℝ) * Real.pi + (S.card : ℝ) * Real.pi := by push_cast; ring
      _ ≤ ∑ p ∈ Vp ∪ S, ∑ k : Fin m, vAn (a k) (b' k) (c' k) p := by
          rw [Finset.sum_union hdisj_VS]; linarith
      _ = ∑ k : Fin m, ∑ p ∈ Vp ∪ S, vAn (a k) (b' k) (c' k) p := Finset.sum_comm
      _ ≤ ∑ _ : Fin m, Real.pi := Finset.sum_le_sum fun k _ => hper_tri k
      _ = (m : ℝ) * Real.pi := by simp [Finset.sum_const]
  exact_mod_cast le_of_mul_le_mul_right htot Real.pi_pos
private lemma ngon_lb {n m : ℕ} (hn : 3 ≤ n) {P : Set Plane}
    (hP : IsConvexNGon n P) (hm : HasEquidiameterTriangulation P m) : n - 2 ≤ m := by
  obtain ⟨v, hv, rfl⟩ := cw_ng hn hP
  rcases hm with ⟨T, _, _, hnd, hpw, hunion, _⟩
  choose a b c hnc hTeq using hnd
  have hcr : ∀ k, cross (a k) (b k) (c k) ≠ 0 := fun k => (nt_c _ _ _).mp (hnc k)
  have hpw' : Pairwise (fun k l =>
      Disjoint (interior (tri (a k) (b k) (c k))) (interior (tri (a l) (b l) (c l)))) :=
    fun k l hne => by
      have h0 : Disjoint (interior (T k)) (interior (T l)) := hpw hne
      rwa [hTeq k, hTeq l] at h0
  have hu' : (⋃ k, tri (a k) (b k) (c k)) = convexHull ℝ (Set.range v) := by
    rw [← hunion]; exact Set.iUnion_congr fun k => (hTeq k).symm
  simpa using st_lb hn hv a b c hcr hpw' hu' ∅ (by simp)
private lemma exists_ngon_sub2 {n : ℕ} (hn : 3 ≤ n) :
    ∃ P : Set Plane, IsConvexNGon n P ∧ minEquidiameterTriangles P = n - 2 := by
  let δ : ℝ := Real.pi / (3 * ((n - 2 : ℕ) : ℝ))
  have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ_pos : 0 < δ := div_pos Real.pi_pos (by positivity)
  have hδ_le : δ ≤ Real.pi / 3 := by
    dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 2 by omega)
    linarith [mul_le_mul_of_nonneg_left this Real.pi_pos.le]
  let θ (j : ℕ) : ℝ := (j : ℝ) * δ
  let v (i : Fin n) : Plane :=
    @ite _ (i.1 = 0) (Classical.propDecidable _) (pt 0 0) (uD (θ (i.1 - 1)))
  have hv0 : v ⟨0, by omega⟩ = pt 0 0 := if_pos rfl
  have hv_pos : ∀ i : Fin n, 0 < i.1 → v i = uD (θ (i.1 - 1)) := fun i hi => if_neg hi.ne'
  have hθ_bound : ∀ i : Fin n, 0 < i.1 → 0 ≤ θ (i.1 - 1) ∧ θ (i.1 - 1) ≤ Real.pi / 3 :=
    fun i hi => ⟨by dsimp [θ]; positivity, by
      dsimp [θ, δ]
      have : ((i.1 - 1 : ℕ) : ℝ) ≤ ((n - 2 : ℕ) : ℝ) :=
        by exact_mod_cast (show i.1 - 1 ≤ n - 2 by omega)
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [mul_le_mul_of_nonneg_left this Real.pi_pos.le]⟩
  have hv_ccw : iCW v := fun i j k hij hjk => by
    change i.1 < j.1 at hij; change j.1 < k.1 at hjk
    by_cases hi0 : i.1 = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, hv0, hv_pos j (by omega), hv_pos k (by omega)]
      have heq : cross (pt 0 0) (uD (θ (j.1 - 1))) (uD (θ (k.1 - 1))) =
          Real.sin (θ (k.1 - 1) - θ (j.1 - 1)) := by
        unfold cross uD; simp only [px_pt, py_pt, Real.sin_sub]; ring
      rw [heq]
      have hlt : ((j.1 - 1 : ℕ) : ℝ) < ((k.1 - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show j.1 - 1 < k.1 - 1 by omega)
      have hdiff_pos : 0 < θ (k.1 - 1) - θ (j.1 - 1) := by
        dsimp [θ]; rw [← sub_mul]; exact mul_pos (sub_pos.mpr hlt) hδ_pos
      have hdiff_pi : θ (k.1 - 1) - θ (j.1 - 1) < Real.pi := by
        linarith [(hθ_bound j (by omega)).1, (hθ_bound k (by omega)).2, Real.pi_pos]
      exact Real.sin_pos_of_pos_of_lt_pi hdiff_pos hdiff_pi
    · rw [hv_pos i (by omega), hv_pos j (by omega), hv_pos k (by omega)]
      set α := θ (i.1 - 1); set β := θ (j.1 - 1); set γ := θ (k.1 - 1)
      have hαβ : 0 < β - α := by
        dsimp [α, β, θ]
        exact sub_pos.mpr (mul_lt_mul_of_pos_right (by exact_mod_cast (show i.1 - 1 < j.1 - 1 by
          omega)) hδ_pos)
      have hβγ : 0 < γ - β := by
        dsimp [β, γ, θ]
        exact sub_pos.mpr (mul_lt_mul_of_pos_right (by exact_mod_cast (show j.1 - 1 < k.1 - 1 by
          omega)) hδ_pos)
      have hαγ : γ - α ≤ Real.pi / 3 := by
        linarith [(hθ_bound i (by omega)).1, (hθ_bound k (by omega)).2]
      have hid : cross (uD α) (uD β) (uD γ) =
          4 * Real.sin ((β - α) / 2) * Real.sin ((γ - β) / 2) * Real.sin ((γ - α) / 2) := by
        have h1 : cross (uD α) (uD β) (uD γ) =
            Real.sin (β - α) + Real.sin (γ - β) - Real.sin (γ - α) := by
          unfold cross uD; simp only [px_pt, py_pt, Real.sin_sub]; ring
        let u := (β - α) / 2; let w := (γ - β) / 2
        change cross (uD α) (uD β) (uD γ) =
          4 * Real.sin u * Real.sin w * Real.sin ((γ - α) / 2)
        rw [h1, show β - α = 2 * u by dsimp [u]; ring, show γ - β = 2 * w by dsimp [w]; ring,
          show γ - α = 2 * (u + w) by dsimp [u, w]; ring,
          show 2 * (u + w) / 2 = u + w by ring,
          Real.sin_two_mul u, Real.sin_two_mul w, Real.sin_two_mul (u + w),
          Real.sin_add, Real.cos_add]
        have cu := Real.sin_sq_add_cos_sq u; have cw := Real.sin_sq_add_cos_sq w
        linear_combination -(2 * Real.sin w * Real.cos w) * cu - (2 * Real.sin u * Real.cos u) * cw
      rw [hid]
      have s1 := Real.sin_pos_of_pos_of_lt_pi (half_pos hαβ) (by linarith [Real.pi_pos])
      have s2 := Real.sin_pos_of_pos_of_lt_pi (half_pos hβγ) (by linarith [Real.pi_pos])
      have s3 := Real.sin_pos_of_pos_of_lt_pi (show 0 < (γ - α) / 2 by linarith)
        (by linarith [Real.pi_pos])
      positivity
  let P := convexHull ℝ (Set.range v); have hP : IsConvexNGon n P := ng_c hn hv_ccw
  have hhas : HasEquidiameterTriangulation P (n - 2) := by
    obtain ⟨hcr, hpw, hu⟩ := ccw_vfan hn hv_ccw
    refine ⟨fun j => tri (v ⟨0, by omega⟩) (v ⟨j.1 + 1, by omega⟩) (v ⟨j.1 + 2, by omega⟩),
      1, one_pos, fun j => isNd_tri (hcr j).ne', hpw, hu, fun j => ?_⟩
    rw [dm_tr, hv0, hv_pos ⟨j.1 + 1, by omega⟩ (by dsimp; omega),
      hv_pos ⟨j.1 + 2, by omega⟩ (by dsimp; omega)]
    have d0 : ∀ α : ℝ, dist (pt 0 0) (uD α) = 1 := fun α => by
      rw [dist_comm, show pt 0 0 = (0 : Plane) by apply pt_ext <;> rfl, dist_zero_right]
      exact nm_ud α
    rw [d0, dist_comm (uD _) (pt 0 0), d0]
    have hchord : dist (uD (θ j.1)) (uD (θ (j.1 + 1))) ≤ 1 := by
      have hsq : dist (uD (θ j.1)) (uD (θ (j.1 + 1))) ^ 2 = 2 - 2 * Real.cos δ := by
        rw [dsq_eq]; simp only [uD, px_pt, py_pt]
        have hdiff : θ (j.1 + 1) - θ j.1 = δ := by dsimp [θ]; push_cast; ring
        rw [← hdiff, Real.cos_sub]
        linear_combination (Real.cos_sq_add_sin_sq (θ j.1)) +
          (Real.cos_sq_add_sin_sq (θ (j.1 + 1)))
      have hcos_ge : (1 : ℝ) / 2 ≤ Real.cos δ := by
        rw [← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hδ_pos.le (by linarith [Real.pi_pos]) hδ_le
      exact (sq_le_sq₀ dist_nonneg zero_le_one).mp (by linarith)
    exact max_eq_left (max_le (by simpa using hchord) le_rfl)
  refine ⟨P, hP, le_antisymm (Nat.sInf_le hhas)
    (le_csInf ⟨n - 2, hhas⟩ fun m hm => ngon_lb hn hP hm)⟩
private lemma ex_etri {n m : ℕ} (hn : 3 ≤ n) {v : Fin n → Plane}
    (hv : iCW v) (a b c : Fin m → Plane) (hnd : ∀ k, cross (a k) (b k) (c k) ≠ 0)
    (hunion : (⋃ k, tri (a k) (b k) (c k)) = convexHull ℝ (Set.range v)) (i : Fin n) :
    ∃ (k : Fin m) (u₁ u₂ w : Plane),
      tri (a k) (b k) (c k) = tri u₁ u₂ w ∧
      (w = a k ∨ w = b k ∨ w = c k) ∧
      u₁ = v i ∧ u₂ ∈ segment ℝ (v i) (v (cNx i)) ∧ u₂ ≠ v i := by
  let P := convexHull ℝ (Set.range v); let p0 := v i; let p1 := v (cNx i)
  have hp01 : 0 < dist p0 p1 := dist_pos.mpr fun e =>
    cN_ne (by omega) i (cw_ij hn hv e.symm)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 => by
    subst hm0
    have h1 : p0 ∈ convexHull ℝ (Set.range v) := subset_convexHull ℝ _ ⟨i, rfl⟩
    rw [← hunion] at h1; simp at h1
  have htk : ∀ k : Fin m, ∃ t : ℝ, 0 < t ∧ (p0 ∉ tri (a k) (b k) (c k) →
      lerp p0 p1 t ∉ tri (a k) (b k) (c k)) := fun k => by
    by_cases h : p0 ∈ tri (a k) (b k) (c k)
    · exact ⟨1 / 2, by norm_num, fun hn => False.elim (hn h)⟩
    · have hclosed : IsClosed (tri (a k) (b k) (c k)) := by
        rw [show tri (a k) (b k) (c k) =
          {q | 0 ≤ cross (b k) (c k) q / cross (a k) (b k) (c k)} ∩
          ({q | 0 ≤ cross (c k) (a k) q / cross (a k) (b k) (c k)} ∩
           {q | 0 ≤ cross (a k) (b k) q / cross (a k) (b k) (c k)}) by
          ext q; exact mt_nn (hnd k) q]
        exact (isClosed_le continuous_const ((ct_cr _ _).div_const _)).inter
          ((isClosed_le continuous_const ((ct_cr _ _).div_const _)).inter
            (isClosed_le continuous_const ((ct_cr _ _).div_const _)))
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl p0 h
      let t := min (1 / 2) (ε / (2 * dist p0 p1))
      have ht : 0 < t := lt_min (by norm_num) (by positivity)
      refine ⟨t, ht, fun _ => ?_⟩
      exact hball (by
        rw [Metric.mem_ball, dist_comm, dl_l p0 p1 ht.le]
        have := (le_div_iff₀ (mul_pos two_pos hp01)).mp (min_le_right (1 / 2) (ε / (2 * dist p0
          p1)))
        change t * (2 * dist p0 p1) ≤ ε at this; linarith)
  have htk' : ∀ k : Fin m, ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧
      (p0 ∉ tri (a k) (b k) (c k) → ∀ s, 0 ≤ s → s ≤ t →
        lerp p0 p1 s ∉ tri (a k) (b k) (c k)) := fun k => by
    by_cases h : p0 ∈ tri (a k) (b k) (c k)
    · exact ⟨1 / 2, by norm_num, le_rfl, fun hn => False.elim (hn h)⟩
    · have hclosed : IsClosed (tri (a k) (b k) (c k)) := by
        rw [show tri (a k) (b k) (c k) =
          {q | 0 ≤ cross (b k) (c k) q / cross (a k) (b k) (c k)} ∩
          ({q | 0 ≤ cross (c k) (a k) q / cross (a k) (b k) (c k)} ∩
           {q | 0 ≤ cross (a k) (b k) q / cross (a k) (b k) (c k)}) by
          ext q; exact mt_nn (hnd k) q]
        exact (isClosed_le continuous_const ((ct_cr _ _).div_const _)).inter
          ((isClosed_le continuous_const ((ct_cr _ _).div_const _)).inter
            (isClosed_le continuous_const ((ct_cr _ _).div_const _)))
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl p0 h
      let t := min (1 / 2) (ε / (2 * dist p0 p1))
      refine ⟨t, lt_min (by norm_num) (by positivity), min_le_left _ _, fun _ s hs0 hst =>
        hball (by
          rw [Metric.mem_ball, dist_comm, dl_l p0 p1 hs0]
          have h1 : s * dist p0 p1 ≤ t * dist p0 p1 := mul_le_mul_of_nonneg_right hst hp01.le
          have h2 := (le_div_iff₀ (mul_pos two_pos hp01)).mp
            (min_le_right (1 / 2) (ε / (2 * dist p0 p1)))
          change t * (2 * dist p0 p1) ≤ ε at h2; linarith)⟩
  clear htk
  choose tf htf0 htf1 htf using htk'
  obtain ⟨kmin, _, hmin⟩ := (Finset.univ : Finset (Fin m)).exists_min_image tf
    ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  let t0 := tf kmin; have ht0_0 : 0 < t0 := htf0 kmin; have ht0_1 : t0 ≤ 1 / 2 := htf1 kmin
  let q := lerp p0 p1 t0
  have hqP : q ∈ convexHull ℝ (Set.range v) :=
    (convex_convexHull ℝ (Set.range v)) (subset_convexHull ℝ _ ⟨i, rfl⟩)
      (subset_convexHull ℝ _ ⟨cNx i, rfl⟩) (by linarith) ht0_0.le (by ring)
  rw [← hunion] at hqP
  obtain ⟨k, hqk⟩ := Set.mem_iUnion.mp hqP
  have hpk : p0 ∈ tri (a k) (b k) (c k) := by
    by_contra hnot
    exact htf k hnot t0 ht0_0.le (hmin k (Finset.mem_univ k)) hqk
  have hqp0 : q ≠ p0 := dist_pos.mp (by
    rw [dist_comm, dl_l p0 p1 ht0_0.le]; exact mul_pos ht0_0 hp01)
  have hsubT : tri (a k) (b k) (c k) ⊆ P := fun z hz =>
    by dsimp only [P]; rw [← hunion]; exact Set.mem_iUnion.mpr ⟨k, hz⟩
  have haP : a k ∈ P := hsubT ct0
  have hbP : b k ∈ P := hsubT ct1
  have hcP : c k ∈ P := hsubT ct2
  have hge_a := (cw_mm hn hv (a k)).mp haP i
  have hge_b := (cw_mm hn hv (b k)).mp hbP i
  have hge_c := (cw_mm hn hv (c k)).mp hcP i
  have htwo : ∀ x y z : Plane, tri (a k) (b k) (c k) = tri x y z →
      (z = a k ∨ z = b k ∨ z = c k) →
      x ∈ P → y ∈ P → z ∈ P →
      cross p0 p1 x = 0 → cross p0 p1 y = 0 → 0 < cross p0 p1 z →
      ∃ u₁ u₂ w, tri (a k) (b k) (c k) = tri u₁ u₂ w ∧ (w = a k ∨ w = b k ∨ w = c k) ∧
        u₁ = p0 ∧ u₂ ∈ segment ℝ p0 p1 ∧ u₂ ≠ p0 := by
    intro x y z hteq hzv hxP hyP _ hx0 hy0 hzpos
    have hxs := (ccw_ee hn hv i hxP).mp hx0
    have hys := (ccw_ee hn hv i hyP).mp hy0
    have hin_xy : ∀ r ∈ tri x y z, cross p0 p1 r = 0 →
        ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧ r = s • x + t • y := fun r hr hr0 => by
      obtain ⟨w0, w1, w2, hw0, hw1, hw2, hws, rfl⟩ := (mem_tri x y z r).mp hr
      rw [cr_br p0 p1 x y z w0 w1 w2 hws, hx0, hy0, mul_zero, mul_zero, add_zero, zero_add] at hr0
      have hw20 : w2 = 0 := (mul_eq_zero.mp hr0).resolve_right hzpos.ne'
      exact ⟨w0, w1, hw0, hw1, by linarith, by rw [hw20, zero_smul, add_zero]⟩
    obtain ⟨sp, tp, hsp, htp, hstp, hpeq⟩ := hin_xy p0 (hteq ▸ hpk) (by unfold cross; ring)
    obtain ⟨sx, tx, hsx, htx, hstx, hxeq⟩ := hxs; obtain ⟨sy, ty, hsy, hty, hsty, hyeq⟩ := hys
    have htxy : sp * tx + tp * ty = 0 := by
      have : (sp * tx + tp * ty) • (p1 - p0) = 0 := by
        calc (sp * tx + tp * ty) • (p1 - p0)
            = sp • (sx • p0 + tx • p1) + tp • (sy • p0 + ty • p1) - p0 := by
              rw [show sx = 1 - tx by linarith, show sy = 1 - ty by linarith,
                show sp = 1 - tp by linarith]; module
          _ = 0 := by rw [hxeq, hyeq, ← hpeq, sub_self]
      exact (smul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr (dist_pos.mp hp01).symm)
    have hxy_ne : x ≠ y := fun e => by
      obtain ⟨sq', tq', _, _, hstq, hqeq⟩ := hin_xy q (hteq ▸ hqk)
        (by dsimp [q, lerp]; unfold cross; simp only [px_add, py_add, px_smul, py_smul]; ring)
      rw [e, ← add_smul, hstq, one_smul] at hqeq; rw [e, ← add_smul, hstp, one_smul] at hpeq
      exact hqp0 (hqeq.trans hpeq.symm)
    by_cases hsp0 : 0 < sp
    · have htx0 : tx = 0 := (mul_eq_zero.mp (le_antisymm
        (by linarith [mul_nonneg htp hty]) (mul_nonneg hsp0.le htx))).resolve_left hsp0.ne'
      have hx_eq : x = p0 := by
        rw [← hxeq, htx0, show sx = 1 by linarith, one_smul, zero_smul, add_zero]
      exact ⟨x, y, z, hteq, hzv, hx_eq, ⟨sy, ty, hsy, hty, hsty, hyeq⟩, hx_eq ▸ hxy_ne.symm⟩
    · have htp0 : 0 < tp := by linarith
      have hty0 : ty = 0 := (mul_eq_zero.mp (le_antisymm
        (by linarith [mul_nonneg hsp htx]) (mul_nonneg htp0.le hty))).resolve_left htp0.ne'
      have hy_eq : y = p0 := by
        rw [← hyeq, hty0, show sy = 1 by linarith, one_smul, zero_smul, add_zero]
      exact ⟨y, x, z, hteq.trans (tr_01 y x z), hzv, hy_eq,
        ⟨sx, tx, hsx, htx, hstx, hxeq⟩, fun e => hxy_ne (e.trans hy_eq.symm)⟩
  have hnot_one : ∀ x y z : Plane, tri (a k) (b k) (c k) = tri x y z →
      0 ≤ cross p0 p1 x → 0 < cross p0 p1 y → 0 < cross p0 p1 z → False := by
    intro x y z hteq _ hy hz
    have hsingle : ∀ r ∈ tri x y z, cross p0 p1 r = 0 → r = x := fun r hr hr0 => by
      obtain ⟨w0, w1, w2, hw0, hw1, hw2, hws, rfl⟩ := (mem_tri x y z r).mp hr
      rw [cr_br p0 p1 x y z w0 w1 w2 hws] at hr0
      have m0 := mul_nonneg hw0 ‹0 ≤ cross p0 p1 x›
      have m1 := mul_nonneg hw1 hy.le; have m2 := mul_nonneg hw2 hz.le
      have z1 : w1 = 0 := (mul_eq_zero.mp (le_antisymm (by linarith) m1)).resolve_right hy.ne'
      have z2 : w2 = 0 := (mul_eq_zero.mp (le_antisymm (by linarith) m2)).resolve_right hz.ne'
      rw [z1, z2, show w0 = 1 by linarith]; simp
    have ep := hsingle p0 (hteq ▸ hpk) (by unfold cross; ring)
    have eq := hsingle q (hteq ▸ hqk)
      (by dsimp [q, lerp]; unfold cross; simp only [px_add, py_add, px_smul, py_smul]; ring)
    exact hqp0 (eq.trans ep.symm)
  have hnot_three : ¬ (cross p0 p1 (a k) = 0 ∧ cross p0 p1 (b k) = 0 ∧ cross p0 p1 (c k) = 0) := by
    rintro ⟨za, zb, zc⟩
    obtain ⟨sa, ta, _, _, hsta, ea⟩ := (ccw_ee hn hv i haP).mp za
    obtain ⟨sb, tb, _, _, hstb, eb⟩ := (ccw_ee hn hv i hbP).mp zb
    obtain ⟨sc, tc, _, _, hstc, ec⟩ := (ccw_ee hn hv i hcP).mp zc
    refine hnd k ?_
    rw [← ea, ← eb, ← ec, show sa = 1 - ta by linarith, show sb = 1 - tb by linarith,
      show sc = 1 - tc by linarith]
    unfold cross; simp only [px_add, py_add, px_smul, py_smul]; ring
  by_cases za : cross p0 p1 (a k) = 0
  · by_cases zb : cross p0 p1 (b k) = 0
    · exact ⟨k, htwo (a k) (b k) (c k) rfl (Or.inr (Or.inr rfl)) haP hbP hcP za zb
        (lt_of_le_of_ne hge_c (Ne.symm fun zc => hnot_three ⟨za, zb, zc⟩))⟩
    · by_cases zc : cross p0 p1 (c k) = 0
      · exact ⟨k, htwo (c k) (a k) (b k) (tr_cy _ _ _) (Or.inr (Or.inl rfl)) hcP haP hbP zc za
          (lt_of_le_of_ne hge_b (Ne.symm zb))⟩
      · exact False.elim (hnot_one (a k) (b k) (c k) rfl hge_a
          (lt_of_le_of_ne hge_b (Ne.symm zb)) (lt_of_le_of_ne hge_c (Ne.symm zc)))
  · have pa : 0 < cross p0 p1 (a k) := lt_of_le_of_ne hge_a (Ne.symm za)
    by_cases zb : cross p0 p1 (b k) = 0
    · by_cases zc : cross p0 p1 (c k) = 0
      · exact ⟨k, htwo (b k) (c k) (a k) (tr_cy _ _ _).symm (Or.inl rfl) hbP hcP haP zb zc pa⟩
      · exact False.elim (hnot_one (b k) (c k) (a k) (tr_cy _ _ _).symm hge_b
          (lt_of_le_of_ne hge_c (Ne.symm zc)) pa)
    · exact False.elim (hnot_one (c k) (a k) (b k) (tr_cy _ _ _) hge_c pa
        (lt_of_le_of_ne hge_b (Ne.symm zb)))
private lemma ccw_parab {n : ℕ} {ε : ℝ} (hε : 0 < ε) {x : Fin n → ℝ}
    (hx : StrictAnti x) : iCW (fun i => pt (x i) (ε * x i * (1 - x i))) := by
  intro i j k hij hjk
  have h1 : 0 < x i - x j := sub_pos.mpr (hx hij); have h2 : 0 < x j - x k := sub_pos.mpr (hx hjk)
  have h3 : 0 < x i - x k := by linarith
  have hid : cross (pt (x i) (ε * x i * (1 - x i))) (pt (x j) (ε * x j * (1 - x j)))
      (pt (x k) (ε * x k * (1 - x k))) = ε * (x i - x j) * (x j - x k) * (x i - x k) := by
    unfold cross; simp only [px_pt, py_pt]; ring
  rw [hid]; positivity
private lemma par_bds {n : ℕ} {ε : ℝ} (hε : 0 < ε) {x : Fin n → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    {p : Plane} (hp : p ∈ convexHull ℝ (Set.range fun i => pt (x i) (ε * x i * (1 - x i)))) :
    0 ≤ px p ∧ px p ≤ 1 ∧ 0 ≤ py p ∧ py p ≤ ε := by
  have hconv : Convex ℝ {q : Plane | 0 ≤ px q ∧ px q ≤ 1 ∧ 0 ≤ py q ∧ py q ≤ ε} := by
    intro u hu w hw a b ha hb hab
    exact ⟨add_nonneg (mul_nonneg ha hu.1) (mul_nonneg hb hw.1),
      by calc a * px u + b * px w ≤ a * 1 + b * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left hu.2.1 ha) (mul_le_mul_of_nonneg_left hw.2.1 hb)
           _ = 1 := by linarith,
      add_nonneg (mul_nonneg ha hu.2.2.1) (mul_nonneg hb hw.2.2.1),
      by calc a * py u + b * py w ≤ a * ε + b * ε :=
              add_le_add (mul_le_mul_of_nonneg_left hu.2.2.2 ha)
                (mul_le_mul_of_nonneg_left hw.2.2.2 hb)
           _ = ε := by rw [← add_mul, hab, one_mul]⟩
  refine convexHull_min ?_ hconv hp
  rintro _ ⟨i, rfl⟩; simp only [Set.mem_ofPred, px_pt, py_pt]
  have h0 := hx0 i; have h1 := hx1 i
  refine ⟨h0, h1, mul_nonneg (mul_nonneg hε.le h0) (by linarith), ?_⟩
  have : x i * (1 - x i) ≤ 1 := mul_le_one₀ h1 (by linarith) (by linarith)
  rw [mul_assoc]; exact mul_le_of_le_one_right hε.le this
private lemma ngon_2n5 {n : ℕ} (hn : 5 ≤ n) :
    ∃ P : Set Plane, IsConvexNGon n P ∧
      (∀ m, HasEquidiameterTriangulation P m → 2 * n - 5 ≤ m) ∧
      2 * n - 5 ≤ minEquidiameterTriangles P := by
  classical
  have hn3 : 3 ≤ n := by omega
  have hnr : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let δ : ℝ := 1 / (10 * (n : ℝ) ^ 2); let ε : ℝ := δ / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hcap_le : ((n - 2 : ℕ) : ℝ) * δ < 1 / (10 * (n : ℝ)) := by
    dsimp [δ]
    have h1 : ((n - 2 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (show n - 2 < n by omega)
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h10n : 1 / (10 * (n : ℝ)) ≤ 1 / 50 := by gcongr; linarith
  let x (i : Fin n) : ℝ := @ite _ (i.1 < n - 1) (Classical.propDecidable _) (1 - (i.1 : ℝ) * δ) 0
  have hx_lt : ∀ i : Fin n, i.1 < n - 1 → x i = 1 - (i.1 : ℝ) * δ := fun _ hi => if_pos hi
  have hx_last : x ⟨n - 1, by omega⟩ = 0 := if_neg (Nat.lt_irrefl _)
  have hx_anti : StrictAnti x := fun i j hij => by
    change i.1 < j.1 at hij
    by_cases hj : j.1 < n - 1
    · rw [hx_lt i (by omega), hx_lt j hj]
      have : (i.1 : ℝ) < (j.1 : ℝ) := by exact_mod_cast hij
      linarith [mul_lt_mul_of_pos_right this hδ]
    · have hj_eq : j.1 = n - 1 := by have := j.2; omega
      rw [show j = ⟨n - 1, by omega⟩ from Fin.ext hj_eq, hx_last,
        hx_lt i (by change i.1 < j.1 at hij; omega)]
      have : (i.1 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show i.1 ≤ n - 2 by omega)
      linarith [mul_le_mul_of_nonneg_right this hδ.le]
  have hx0 : ∀ i : Fin n, 0 ≤ x i := fun i => by
    simpa [hx_last] using hx_anti.antitone (show i ≤ ⟨n - 1, by omega⟩ by change i.1 ≤ n - 1; omega)
  have hx1 : ∀ i : Fin n, x i ≤ 1 := fun i => by
    have h0 : x ⟨0, by omega⟩ = 1 := by rw [hx_lt ⟨0, by omega⟩ (by dsimp; omega)]; simp
    simpa [h0] using hx_anti.antitone (show (⟨0, by omega⟩ : Fin n) ≤ i from Nat.zero_le i.1)
  let v (i : Fin n) : Plane := pt (x i) (ε * x i * (1 - x i))
  have hv : iCW v := ccw_parab hε hx_anti; let P := convexHull ℝ (Set.range v)
  have hP : IsConvexNGon n P := ng_c hn3 hv
  have hlow : ∀ m : ℕ, HasEquidiameterTriangulation P m → 2 * n - 5 ≤ m := by
    intro m ⟨T, r, hr, hnd, hpw, hunion, hdiam⟩
    by_cases hr_small : r ≤ 1 / (2 * (n : ℝ))
    · have hseg : segment ℝ (pt 0 0) (pt 1 0) ⊆ P := by
        rw [← convexHull_pair]
        refine convexHull_mono fun z hz => ?_
        rcases Set.mem_insert_iff.mp hz with rfl | h
        · exact ⟨⟨n - 1, by omega⟩, by dsimp [v]; simp [hx_last]⟩
        · rw [Set.mem_singleton_iff.mp h]
          exact ⟨⟨0, by omega⟩, by dsimp [v]; rw [hx_lt _ (by dsimp; omega)]; simp⟩
      have hcov := seg_cover_bound ⟨hr, T, hnd, hpw, hunion, hdiam⟩ hseg
      have hd01 : dist (pt 0 0) (pt 1 0) = 1 :=
        (sq_eq_sq₀ dist_nonneg zero_le_one).mp (by rw [dsq_eq]; simp [px_pt, py_pt])
      rw [hd01] at hcov
      have hmr : (1 : ℝ) ≤ (m : ℝ) * (1 / (2 * (n : ℝ))) :=
        hcov.trans (mul_le_mul_of_nonneg_left hr_small (Nat.cast_nonneg m))
      have : 2 * (n : ℝ) ≤ (m : ℝ) := by
        have h1 : (1 : ℝ) ≤ (m : ℝ) / (2 * (n : ℝ)) := by rwa [mul_one_div] at hmr
        have h2 := (le_div_iff₀ (show (0 : ℝ) < 2 * (n : ℝ) by positivity)).mp h1
        linarith
      have h2n : 2 * n ≤ m := by exact_mod_cast this
      omega
    · have hr_big : 1 / (2 * (n : ℝ)) < r := not_le.mp hr_small
      choose a b c hnc hTeq using hnd
      have hcr : ∀ k, cross (a k) (b k) (c k) ≠ 0 := fun k => (nt_c _ _ _).mp (hnc k)
      have hpw' : Pairwise (fun k l =>
          Disjoint (interior (tri (a k) (b k) (c k))) (interior (tri (a l) (b l) (c l)))) :=
        fun k l hne => by
          have h0 : Disjoint (interior (T k)) (interior (T l)) := hpw hne
          rwa [hTeq k, hTeq l] at h0
      have hu' : (⋃ k, tri (a k) (b k) (c k)) = P := by
        rw [← hunion]; exact Set.iUnion_congr fun k => (hTeq k).symm
      have hδ_tiny : δ ≤ 1 / (50 * (n : ℝ)) := by
        dsimp [δ]; rw [one_div_le_one_div (by positivity) (by positivity)]
        rw [sq]; linarith [mul_le_mul_of_nonneg_left hnr (show (0 : ℝ) ≤ 10 * n by positivity)]
      have hε_tiny : ε ≤ 1 / (400 * (n : ℝ)) := by
        have he : (1 : ℝ) / (400 * (n : ℝ)) = (1 / (50 * (n : ℝ))) / 8 := by ring
        rw [he]; dsimp only [ε]; linarith
      have hcap_w : ∀ j : Fin (n - 2), ∃ w : Plane,
          (∃ k : Fin m, w = a k ∨ w = b k ∨ w = c k) ∧
          0 ≤ px w ∧ x ⟨j.1, by omega⟩ - r ≤ px w ∧ px w ≤ x ⟨j.1, by omega⟩ - r + ε := by
        intro j
        let ij : Fin n := ⟨j.1, by omega⟩
        have hnxt : cNx ij = ⟨j.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp [cNx, ij]; exact Nat.mod_eq_of_lt (by omega))
        obtain ⟨k, u₁, u₂, w, hteq, hwv, rfl, hu2_seg, _⟩ :=
          ex_etri hn3 hv a b c hcr hu' ij
        rw [hnxt] at hu2_seg
        have hwP : w ∈ P := by
          rw [← hu']; refine Set.mem_iUnion.mpr ⟨k, ?_⟩
          rw [hteq]; exact subset_convexHull ℝ _ (by simp)
        have hwb := par_bds hε hx0 hx1 hwP
        have hvj_b := par_bds hε hx0 hx1 (subset_convexHull ℝ _ ⟨ij, rfl⟩)
        have hu2_P : u₂ ∈ P := by
          rw [← hu']; refine Set.mem_iUnion.mpr ⟨k, ?_⟩
          rw [hteq]; exact subset_convexHull ℝ _ (by simp)
        have hu2_b := par_bds hε hx0 hx1 hu2_P
        have hxj : x ij = 1 - (j.1 : ℝ) * δ := hx_lt ij (by dsimp [ij]; omega)
        have hxj1 : x ⟨j.1 + 1, by omega⟩ = 1 - ((j.1 + 1 : ℕ) : ℝ) * δ :=
          hx_lt _ (by dsimp; omega)
        have hu2_x : x ⟨j.1 + 1, by omega⟩ ≤ px u₂ ∧ px u₂ ≤ x ij := by
          obtain ⟨s, t, hs, ht, hst, rfl⟩ := hu2_seg; simp only [v, px_add, px_smul, px_pt]
          have hlt' : x ⟨j.1 + 1, by omega⟩ < x ij := by rw [hxj, hxj1]; push_cast; linarith
          have h1 : x ⟨j.1 + 1, by omega⟩ ≤ s * x ij + t * x ⟨j.1 + 1, by omega⟩ := by
            linarith [mul_le_mul_of_nonneg_left hlt'.le hs,
              show (s + t) * x ⟨j.1 + 1, by omega⟩ = x ⟨j.1 + 1, by omega⟩ by rw [hst, one_mul]]
          have h2 : s * x ij + t * x ⟨j.1 + 1, by omega⟩ ≤ x ij := by
            linarith [mul_le_mul_of_nonneg_left hlt'.le ht,
              show (s + t) * x ij = x ij by rw [hst, one_mul]]
          exact ⟨h1, h2⟩
        have hxj1_lo : 1 - 1 / (10 * (n : ℝ)) < x ⟨j.1 + 1, by omega⟩ := by
          rw [hxj1]
          have hjle : ((j.1 + 1 : ℕ) : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by
            exact_mod_cast (show j.1 + 1 ≤ n - 2 by omega)
          linarith [mul_le_mul_of_nonneg_right hjle hδ.le]
        have hdk : Metric.diam (tri (v ij) u₂ w) = r := by
          rw [← hteq]; change Metric.diam (convexHull ℝ _) = r; rw [← hTeq k]; exact hdiam k
        rw [dm_tr] at hdk
        have hd12 : dist (v ij) u₂ < r := by
          have h1 := d_le_add (v ij) u₂; have hpx_v : px (v ij) = x ij := rfl
          have hdx : |px (v ij) - px u₂| ≤ δ := by
            rw [hpx_v, abs_of_nonneg (by linarith [hu2_x.2])]
            rw [hxj, hxj1] at *; push_cast at *; linarith [hu2_x.1]
          have hdy : |py (v ij) - py u₂| ≤ ε :=
            abs_le.mpr ⟨by linarith [hvj_b.2.2.1, hu2_b.2.2.2],
              by linarith [hu2_b.2.2.1, hvj_b.2.2.2]⟩
          have : 1 / (50 * (n : ℝ)) + 1 / (400 * (n : ℝ)) < 1 / (2 * (n : ℝ)) := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
            field_simp; linarith
          linarith
        have hmax_w : max (dist u₂ w) (dist w (v ij)) = r := by
          rcases max_choice (dist (v ij) u₂) (max (dist u₂ w) (dist w (v ij))) with hc | hc
          · rw [hc] at hdk; linarith
          · rwa [← hc]
        have hxw_lt : px w < x ⟨j.1 + 1, by omega⟩ := by
          by_contra hge
          have hge' : x ⟨j.1 + 1, by omega⟩ ≤ px w := not_lt.mp hge
          have hsmall : ∀ z : Plane, x ⟨j.1 + 1, by omega⟩ ≤ px z → px z ≤ 1 →
              0 ≤ py z → py z ≤ ε → dist z w < r := fun z hz1 hz2 hzy1 hzy2 => by
            have d1 := d_le_add z w
            have dx : |px z - px w| ≤ 1 / (10 * (n : ℝ)) :=
              abs_le.mpr ⟨by linarith [hwb.2.1], by linarith [hwb.1]⟩
            have dy : |py z - py w| ≤ ε :=
              abs_le.mpr ⟨by linarith [hwb.2.2.2], by linarith [hwb.2.2.1]⟩
            have : 1 / (10 * (n : ℝ)) + 1 / (400 * (n : ℝ)) < 1 / (2 * (n : ℝ)) := by
              have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
              field_simp; linarith
            linarith
          have s1 := hsmall u₂ hu2_x.1 hu2_b.2.1 hu2_b.2.2.1 hu2_b.2.2.2
          have s2 := hsmall (v ij) (by simp only [v, px_pt]; linarith [hu2_x.1, hu2_x.2]) hvj_b.2.1
            hvj_b.2.2.1 hvj_b.2.2.2
          rw [dist_comm] at s2; linarith [max_lt s1 s2]
        have hlo_w : x ij - r ≤ px w := by
          have h1 : dist w (v ij) ≤ r := hmax_w ▸ le_max_right _ _
          have h2 := (abs_le.mp (apx (v ij) w)).2
          rw [dist_comm] at h2; change x ij - px w ≤ dist w (v ij) at h2; linarith
        have hhi_w : px w ≤ x ij - r + ε := by
          have hup : ∀ z : Plane, px w ≤ px z → px z ≤ x ij → 0 ≤ py z → py z ≤ ε →
              dist z w ≤ (x ij - px w) + ε := fun z hz1 hz2 hzy1 hzy2 => by
            have d1 := d_le_add z w; rw [abs_of_nonneg (by linarith)] at d1
            have dy : |py z - py w| ≤ ε :=
              abs_le.mpr ⟨by linarith [hwb.2.2.2], by linarith [hwb.2.2.1]⟩
            linarith
          have u1 := hup u₂ (by linarith [hu2_x.1]) hu2_x.2 hu2_b.2.2.1 hu2_b.2.2.2
          have u2 := hup (v ij) (by
            change px w ≤ x ij; linarith [hu2_x.1, hu2_x.2])
            (show px (v ij) ≤ x ij from le_rfl) hvj_b.2.2.1 hvj_b.2.2.2
          rw [dist_comm] at u2; linarith [hmax_w ▸ max_le u1 u2]
        exact ⟨w, ⟨k, hwv⟩, hwb.1, hlo_w, hhi_w⟩
      choose wf hwf_v hwf_0 hwf_lo hwf_hi using hcap_w
      have hwf_anti : ∀ j₁ j₂ : Fin (n - 2), j₁ < j₂ → px (wf j₂) < px (wf j₁) := by
        intro j₁ j₂ hlt; change j₁.1 < j₂.1 at hlt
        have h1 := hwf_hi j₂; have h2 := hwf_lo j₁
        rw [hx_lt ⟨j₂.1, by omega⟩ (by dsimp; omega)] at h1
        rw [hx_lt ⟨j₁.1, by omega⟩ (by dsimp; omega)] at h2
        have hj12 : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast hlt
        have : (j₁.1 : ℝ) * δ + δ ≤ (j₂.1 : ℝ) * δ := by
          linarith [mul_le_mul_of_nonneg_right hj12 hδ.le]
        dsimp [ε] at h1; linarith
      let g (t : Fin (n - 3)) : Plane := wf ⟨t.1, by omega⟩
      have hg_inj : Function.Injective g := fun t₁ t₂ heq => by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact (hwf_anti ⟨t₁.1, by omega⟩ ⟨t₂.1, by omega⟩ h).ne (congrArg px heq).symm
        · exact (hwf_anti ⟨t₂.1, by omega⟩ ⟨t₁.1, by omega⟩ h).ne (congrArg px heq)
      let S : Finset Plane := Finset.univ.image g
      have hS_card : S.card = n - 3 := by
        rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
      have hS_spec : ∀ s ∈ S, s ∉ Set.range v ∧ ∃ k : Fin m, s = a k ∨ s = b k ∨ s = c k := by
        intro s hs
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs
        refine ⟨?_, hwf_v ⟨t.1, by omega⟩⟩
        rintro ⟨i, hi⟩
        have hpx_pos : 0 < px (g t) := lt_of_le_of_lt (hwf_0 ⟨n - 3, by omega⟩)
          (hwf_anti ⟨t.1, by omega⟩ ⟨n - 3, by omega⟩ (show t.1 < n - 3 from t.2))
        have hpx_hi : px (g t) < 1 - 1 / (10 * (n : ℝ)) := by
          have h1 := hwf_hi ⟨t.1, by omega⟩
          have h2 : x ⟨t.1, by omega⟩ ≤ 1 := hx1 _
          have : 1 / (10 * (n : ℝ)) + 1 / (400 * (n : ℝ)) < 1 / (2 * (n : ℝ)) := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
            field_simp; linarith
          change px (wf ⟨t.1, _⟩) < _; linarith
        have hpx_eq : x i = px (g t) := congrArg px hi
        by_cases hil : i.1 < n - 1
        · rw [hx_lt i hil] at hpx_eq
          have hile : (i.1 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show i.1 ≤ n - 2 by omega)
          linarith [mul_le_mul_of_nonneg_right hile hδ.le]
        · have hi_eq : i.1 = n - 1 := by have := i.2; omega
          rw [show i = ⟨n - 1, by omega⟩ from Fin.ext hi_eq, hx_last] at hpx_eq
          linarith
      have hbound := st_lb hn3 hv a b c hcr hpw' hu' S hS_spec
      rw [hS_card] at hbound; omega
  obtain ⟨m₀, _, _, hm₀⟩ := unif_bd hn3 hP
  exact ⟨P, hP, hlow, le_csInf ⟨m₀, hm₀⟩ fun m hm => hlow m hm⟩

/-! ### Module 6: Exact `f(3) = 1`, `f(4) = 4`, quadrilateral classification, and Note 1 -/
private lemma quad_diag_gt {v : Fin 4 → Plane} (hv : iCW v) :
    dist (v 0) (v 1) + dist (v 2) (v 3) < dist (v 0) (v 2) + dist (v 1) (v 3) ∧
    dist (v 1) (v 2) + dist (v 3) (v 0) < dist (v 0) (v 2) + dist (v 1) (v 3) := by
  have hstrict_tri : ∀ a x b : Plane, cross a b x ≠ 0 → dist a b < dist a x + dist x b := by
    intro a x b hcr
    refine lt_of_le_of_ne (dist_triangle a x b) fun heq => hcr ?_
    have hdax : 0 < dist a x := dist_pos.mpr fun e => hcr (by subst e; unfold cross; ring)
    have hdxb : 0 < dist x b := dist_pos.mpr fun e => hcr (by subst e; unfold cross; ring)
    have hsq : dist a b ^ 2 = (dist a x + dist x b) ^ 2 := by rw [heq]
    let u := x - a; let w := b - x
    have hnorm : ‖u + w‖ ^ 2 = (‖u‖ + ‖w‖) ^ 2 := by
      have : u + w = b - a := by dsimp [u, w]; abel
      have eu : ‖u‖ = dist a x := by dsimp only [u]; rw [← dist_eq_norm, dist_comm]
      have ew : ‖w‖ = dist x b := by dsimp only [w]; rw [← dist_eq_norm, dist_comm]
      rw [this, ← dist_eq_norm, dist_comm b a, eu, ew]; exact hsq
    have hinn : @inner ℝ Plane _ u w = ‖u‖ * ‖w‖ := by rw [norm_add_sq_real] at hnorm; linarith
    have hlag := lagr_pt u w; rw [hinn] at hlag
    have hcr0 : cross 0 u w = 0 := sq_eq_zero_iff.mp (by linarith)
    calc cross a b x = -cross 0 u w := by
          dsimp [u, w]; unfold cross; simp only [px_sub, py_sub, px_zero, py_zero]; ring
      _ = 0 := by rw [hcr0, neg_zero]
  have hhalf : ∀ w : Fin 4 → Plane, iCW w →
      dist (w 0) (w 1) + dist (w 2) (w 3) < dist (w 0) (w 2) + dist (w 1) (w 3) := by
    intro w hw
    let A := w 0; let B := w 1; let C := w 2; let D := w 3
    have cBDA : 0 < cross B D A := by rw [cr_cyc]; exact hw 0 1 3 f4_01 f4_13
    have cBDC : cross B D C < 0 := by rw [cs12]; linarith [hw 1 2 3 f4_12 f4_23]
    have cACB : cross A C B < 0 := by rw [cs12]; linarith [hw 0 1 2 f4_01 f4_12]
    have cACD : 0 < cross A C D := hw 0 2 3 f4_02 f4_23
    let s := cross B D A / (cross B D A - cross B D C)
    let t := (-cross A C B) / (cross A C D - cross A C B)
    have hs0 : 0 < s := div_pos cBDA (by linarith)
    have hs1 : s < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have ht0 : 0 < t := div_pos (by linarith) (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith); let X := lerp A C s
    have hX_eq : X = lerp B D t := by
      have hden : cross B D A - cross B D C = cross A C D - cross A C B := by unfold cross; ring
      have hd_ne : cross B D A - cross B D C ≠ 0 := by linarith
      have hd_ne2 : cross A C D - cross A C B ≠ 0 := by linarith
      apply pt_ext
      · simp only [X, lerp, px_add, px_smul, s, t, ← hden]; field_simp; unfold cross; ring
      · simp only [X, lerp, py_add, py_smul, s, t, ← hden]; field_simp; unfold cross; ring
    have hdAC : dist A X + dist X C = dist A C := by
      rw [dl_l A C hs0.le, dl_r A C hs1.le]; ring
    have hdBD : dist B X + dist X D = dist B D := by
      rw [hX_eq, dl_l B D ht0.le, dl_r B D ht1.le]; ring
    have hcr1 : cross A B X ≠ 0 := by
      have : cross A B X = s * cross A B C := by
        simp only [X, lerp, cross, px_add, py_add, px_smul, py_smul]; ring
      rw [this]; exact mul_ne_zero hs0.ne' (hw 0 1 2 f4_01 f4_12).ne'
    have hcr2 : cross C D X ≠ 0 := by
      have : cross C D X = (1 - s) * cross C D A := by
        simp only [X, lerp, cross, px_add, py_add, px_smul, py_smul]; ring
      rw [this, cr_cyc]; exact mul_ne_zero (by linarith) (hw 0 2 3 f4_02 f4_23).ne'
    have t1 : dist A B < dist A X + dist B X := by
      have h := hstrict_tri A X B hcr1; rwa [dist_comm X B] at h
    have t2 : dist C D < dist C X + dist X D := hstrict_tri C X D hcr2
    rw [dist_comm X C] at hdAC; linarith
  refine ⟨hhalf v hv, ?_⟩
  have h2 := hhalf _ (cw_r (by omega) hv 1)
  change dist (v 1) (v 2) + dist (v 3) (v 0) < dist (v 1) (v 3) + dist (v 2) (v 0) at h2
  rw [dist_comm (v 2) (v 0)] at h2; linarith
private lemma qd_sp {v : Fin 4 → Plane} (hv : iCW v) :
    cross (v 0) (v 1) (v 2) > 0 ∧ cross (v 0) (v 2) (v 3) > 0 ∧
    Disjoint (interior (tri (v 0) (v 1) (v 2))) (interior (tri (v 0) (v 2) (v 3))) ∧
    tri (v 0) (v 1) (v 2) ∪ tri (v 0) (v 2) (v 3) = convexHull ℝ (Set.range v) := by
  have c1 : 0 < cross (v 0) (v 1) (v 2) := hv 0 1 2 f4_01 f4_12
  have c2 : 0 < cross (v 0) (v 2) (v 3) := hv 0 2 3 f4_02 f4_23
  have hdj : Disjoint (interior (tri (v 0) (v 1) (v 2))) (interior (tri (v 0) (v 2) (v 3))) :=
    dj_sp c1.ne' (u := v 2) (v := v 0)
      (fun e => c1.ne' (by rw [e]; unfold cross; ring))
      (le_of_eq (by unfold cross; ring)) (by rw [cs01, cs12]; linarith)
      (le_of_eq (by unfold cross; ring)) (le_of_eq (by unfold cross; ring))
      (le_of_eq (by unfold cross; ring)) (by rw [cs01]; linarith)
  obtain ⟨_, _, hu⟩ := ccw_vfan (show 3 ≤ 4 by omega) hv
  refine ⟨c1, c2, hdj, ?_⟩
  rw [← hu]; ext p; simp only [Set.mem_iUnion, Set.mem_union]
  refine ⟨fun h => h.elim (fun h0 => ⟨⟨0, by omega⟩, h0⟩) (fun h1 => ⟨⟨1, by omega⟩, h1⟩), ?_⟩
  rintro ⟨⟨j, hj⟩, h⟩
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact Or.inl h
  · exact Or.inr h
private lemma qd_dm {v : Fin 4 → Plane} (hv : iCW v) :
    let D := Metric.diam (convexHull ℝ (Set.range v))
    (∀ i j : Fin 4, dist (v i) (v j) ≤ D) ∧
    (D = dist (v 0) (v 2) ∨ D = dist (v 1) (v 3) ∨
     D = dist (v 0) (v 1) ∨ D = dist (v 1) (v 2) ∨
     D = dist (v 2) (v 3) ∨ D = dist (v 3) (v 0)) := by
  intro D
  let V : Finset Plane := Finset.univ.image v
  have hPeq : convexHull ℝ (Set.range v) = convexHull ℝ (V : Set Plane) := by simp [V]
  have hle : ∀ i j : Fin 4, dist (v i) (v j) ≤ D := fun i j =>
    Metric.dist_le_diam_of_mem (hPeq ▸ bd_hl V)
      (subset_convexHull ℝ _ ⟨i, rfl⟩) (subset_convexHull ℝ _ ⟨j, rfl⟩)
  obtain ⟨p, hp, q, hq, hd⟩ := dm_h (V := V) ⟨v 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _,
    rfl⟩⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
  have hDeq : D = dist (v i) (v j) := by dsimp [D]; rwa [hPeq]
  have hpos : 0 < D := lt_of_lt_of_le
    (dist_pos.mpr fun e => (show (0 : Fin 4) ≠ 1 by omega)
      (cw_ij (by omega) hv e)) (hle 0 1)
  have hij : i ≠ j := fun e => by rw [e, dist_self] at hDeq; linarith
  refine ⟨hle, ?_⟩
  have dc := hDeq.trans (dist_comm (v i) (v j))
  rcases f4c i with rfl | rfl | rfl | rfl <;> rcases f4c j with rfl | rfl | rfl | rfl
  · exact (hij rfl).elim
  · exact .inr (.inr (.inl hDeq))
  · exact .inl hDeq
  · exact .inr (.inr (.inr (.inr (.inr dc))))
  · exact .inr (.inr (.inl dc))
  · exact (hij rfl).elim
  · exact .inr (.inr (.inr (.inl hDeq)))
  · exact .inr (.inl hDeq)
  · exact .inl dc
  · exact .inr (.inr (.inr (.inl dc)))
  · exact (hij rfl).elim
  · exact .inr (.inr (.inr (.inr (.inl hDeq))))
  · exact .inr (.inr (.inr (.inr (.inr hDeq))))
  · exact .inr (.inl dc)
  · exact .inr (.inr (.inr (.inr (.inl dc))))
  · exact (hij rfl).elim
private lemma q_le4 {P : Set Plane} (hP : IsConvexNGon 4 P) :
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ 4 ∧ HasEquidiameterTriangulation P m := by
  suffices h : ∃ m : ℕ, 1 ≤ m ∧ m ≤ 4 ∧ HasEquidiameterTriangulation P m by
    obtain ⟨m, _, hm4, hm⟩ := h; exact ⟨m, ngon_lb (by omega) hP hm, hm4, hm⟩
  have hcore : ∀ w : Fin 4 → Plane, iCW w →
      let Q := convexHull ℝ (Set.range w); let D := Metric.diam Q
      D = dist (w 0) (w 1) →
      dist (w 1) (w 3) ≤ dist (w 0) (w 2) → dist (w 0) (w 2) < D →
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ 4 ∧ HasEquidiameterTriangulation Q m := by
    intro w hw Q D hD hbd_le hac_lt
    obtain ⟨hle, _⟩ := qd_dm hw; obtain ⟨hds1, hds2⟩ := quad_diag_gt hw
    let r1 := dist (w 0) (w 2)
    have hr1_pos : 0 < r1 := dist_pos.mpr fun e =>
      (show (0 : Fin 4) ≠ 2 by omega) (cw_ij (by omega) hw e)
    have hD_lt2 : D < 2 * r1 := by linarith [dist_nonneg (x := w 2) (y := w 3)]
    have hcd_lt : dist (w 2) (w 3) < r1 := by linarith
    obtain ⟨c1, c2, hdisj, hunion⟩ := qd_sp hw
    by_cases hbc : dist (w 1) (w 2) ≤ r1
    · obtain ⟨L1, h1a, h1b, hL1⟩ := cut_tri_1eq
        (show cross (w 2) (w 0) (w 1) ≠ 0 by rw [← cr_cyc]; exact c1.ne') hr1_pos
        (by rw [← hD]; exact hD_lt2) (by rw [dist_comm]) hbc
      have hL1' := hL1.cg_s (tr_cy (w 2) (w 0) (w 1)).symm
      by_cases had : dist (w 3) (w 0) ≤ r1
      · have hd2 : Metric.diam (tri (w 0) (w 2) (w 3)) = r1 := by
          rw [dm_tr]; exact max_eq_left (max_le hcd_lt.le had)
        have hall := (hL1'.append (TriCut.single hr1_pos c2.ne' hd2) hdisj).cg_s hunion
        exact ⟨_, by simp only [List.length_append, List.length_singleton]; omega,
          by simp only [List.length_append, List.length_singleton]; omega,
          od_has hall.toHasOfDiam⟩
      · have had_lt2 : dist (w 3) (w 0) < 2 * r1 := (hle 3 0).trans_lt hD_lt2
        obtain ⟨L2, h2a, h2b, hL2⟩ := cut_tri_1eq
          (show cross (w 2) (w 0) (w 3) ≠ 0 by rw [cs01]; linarith) hr1_pos
          (by rwa [dist_comm]) (by rw [dist_comm]) (by rw [dist_comm]; exact hcd_lt.le)
        have hall := (hL1'.append (hL2.cg_s (tr_01 _ _ _)) hdisj).cg_s hunion
        exact ⟨_, by simp only [List.length_append]; omega,
          by simp only [List.length_append]; omega,
          od_has hall.toHasOfDiam⟩
    · have hbc_gt : r1 < dist (w 1) (w 2) := not_le.mp hbc
      have had_lt : dist (w 3) (w 0) < r1 := by linarith
      let w' (t : Fin 4) : Plane := w ⟨(t.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩
      obtain ⟨c1', c2', hdisj', hunion'⟩ := qd_sp (cw_r (by omega) hw 1)
      have hrange' : Set.range w' = Set.range w := by
        ext z; simp only [w', Set.mem_range]
        exact ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨i, hi⟩ =>
          ⟨⟨(i.1 + 3) % 4, Nat.mod_lt _ (by omega)⟩, by
            rw [← hi]; congr 1; fin_cases i <;> rfl⟩⟩
      rw [hrange'] at hunion'
      let r2 := dist (w 1) (w 2); have hr2_pos : 0 < r2 := lt_trans hr1_pos hbc_gt
      have hd1' : Metric.diam (tri (w' 0) (w' 1) (w' 2)) = r2 := by
        change Metric.diam (tri (w 1) (w 2) (w 3)) = r2; rw [dm_tr]
        exact max_eq_left (max_le (by linarith) (by rw [dist_comm]; linarith))
      obtain ⟨L2, h2a, h2b, hL2⟩ := cut_c1
        (show cross (w 0) (w 1) (w 3) ≠ 0 by
          have : cross (w 0) (w 1) (w 3) = cross (w' 0) (w' 2) (w' 3) := by
            change cross (w 0) (w 1) (w 3) = cross (w 1) (w 3) (w 0); rw [← cr_cyc]
          rw [this]; exact c2'.ne') hr2_pos
        (by rw [← hD]; exact hle 1 2) (by rw [← hD]; linarith)
        (by rw [dist_comm]; linarith) (by linarith)
      have hperm' : tri (w 0) (w 1) (w 3) = tri (w' 0) (w' 2) (w' 3) :=
        (tr_cy (w 0) (w 1) (w 3)).symm
      have hall := ((TriCut.single hr2_pos c1'.ne' hd1').append
        (hL2.cg_s hperm') hdisj').cg_s hunion'
      exact ⟨_, by simp only [List.length_append, List.length_singleton]; omega,
        by simp only [List.length_append, List.length_singleton]; omega,
        od_has hall.toHasOfDiam⟩
  have hside : ∀ w : Fin 4 → Plane, iCW w →
      let Q := convexHull ℝ (Set.range w); let D := Metric.diam Q
      D = dist (w 0) (w 1) →
      dist (w 0) (w 2) < D → dist (w 1) (w 3) < D →
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ 4 ∧ HasEquidiameterTriangulation Q m := by
    intro w hw Q D hD hac hbd
    rcases le_total (dist (w 1) (w 3)) (dist (w 0) (w 2)) with h | h
    · exact hcore w hw hD h hac
    · let u (t : Fin 4) : Plane := refY (w ⟨(5 - t.1) % 4, Nat.mod_lt _ (by omega)⟩)
      have hu : iCW u := by
        intro i j k hij hjk
        have hc : ∀ a b c : Fin 4, cross (refY (w a)) (refY (w b)) (refY (w c)) =
            -cross (w a) (w b) (w c) := fun _ _ _ => cross_refY _ _ _
        have h012 := hw 0 1 2 f4_01 f4_12; have h013 := hw 0 1 3 f4_01 f4_13
        have h023 := hw 0 2 3 f4_02 f4_23; have h123 := hw 1 2 3 f4_12 f4_23
        have h012' : 0 < cross (refY (w 1)) (refY (w 0)) (refY (w 2)) := by
          rw [hc, cs01]; linarith
        have h013' : 0 < cross (refY (w 1)) (refY (w 0)) (refY (w 3)) := by
          rw [hc, cs01]; linarith
        have h123' : 0 < cross (refY (w 1)) (refY (w 3)) (refY (w 2)) := by
          rw [hc, cs12]; linarith
        have h023' : 0 < cross (refY (w 0)) (refY (w 3)) (refY (w 2)) := by
          rw [hc, cs12]; linarith
        rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
        have hcases : (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
            (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3) := by
          change i < j at hij; change j < k at hjk; omega
        have eu : ∀ (a : ℕ) (ha : a < 4) (b : Fin 4), (5 - a) % 4 = b.1 → u ⟨a, ha⟩ = refY (w b) :=
          fun _ _ _ e => congrArg refY (congrArg w (Fin.ext e))
        rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · change 0 < cross (u _) (u _) (u _)
          rw [eu 0 hi 1 rfl, eu 1 hj 0 rfl, eu 2 hk 3 rfl]; exact h013'
        · change 0 < cross (u _) (u _) (u _)
          rw [eu 0 hi 1 rfl, eu 1 hj 0 rfl, eu 3 hk 2 rfl]; exact h012'
        · change 0 < cross (u _) (u _) (u _)
          rw [eu 0 hi 1 rfl, eu 2 hj 3 rfl, eu 3 hk 2 rfl]; exact h123'
        · change 0 < cross (u _) (u _) (u _)
          rw [eu 1 hi 0 rfl, eu 2 hj 3 rfl, eu 3 hk 2 rfl]; exact h023'
      have himg : convexHull ℝ (Set.range u) = refY '' Q := by
        dsimp [Q]; rw [← AffineEquiv.coe_toAffineMap, (refY.toAffineMap).image_convexHull]
        congr 1; ext z; simp only [u, Set.mem_range, Set.mem_image, AffineEquiv.coe_toAffineMap]
        exact ⟨fun ⟨t, ht⟩ => ⟨_, ⟨_, rfl⟩, ht⟩, fun ⟨_, ⟨i, rfl⟩, hz⟩ =>
          ⟨⟨(5 - i.1) % 4, Nat.mod_lt _ (by omega)⟩, by
            rw [← hz]; congr 2; fin_cases i <;> rfl⟩⟩
      have hd_eq : Metric.diam (convexHull ℝ (Set.range u)) = D := by
        rw [himg, diam_sim refY one_pos
          (fun p q => (dist_refY p q).trans (one_mul _).symm) Q, one_mul]
      have hu01 : dist (u 0) (u 1) = dist (w 0) (w 1) := by
        change dist (refY (w 1)) (refY (w 0)) = _; rw [dist_refY, dist_comm]
      have hu02 : dist (u 0) (u 2) = dist (w 1) (w 3) := dist_refY _ _
      have hu13 : dist (u 1) (u 3) = dist (w 0) (w 2) := dist_refY _ _
      obtain ⟨m, hm1, hm4, hm⟩ := hcore u hu (by rw [hd_eq, hu01]; exact hD)
        (by rw [hu13, hu02]; exact h) (by rw [hd_eq, hu02]; exact hbd)
      rcases hm with ⟨T, r0, hr0, hnd, hpw, hun, hdm⟩
      exact ⟨m, hm1, hm4, od_has
        (pullback_sim refY one_pos
          (fun p q => (dist_refY p q).trans (one_mul _).symm)
          ⟨hr0, T, hnd, hpw, hun.trans himg, hdm⟩)⟩
  have hdiag : ∀ w : Fin 4 → Plane, iCW w →
      Metric.diam (convexHull ℝ (Set.range w)) = dist (w 0) (w 2) →
      HasEquidiameterTriangulation (convexHull ℝ (Set.range w)) 2 := by
    intro w hw hD
    obtain ⟨hle, _⟩ := qd_dm hw; obtain ⟨c1, c2, hdisj, hunion⟩ := qd_sp hw
    let D := dist (w 0) (w 2)
    have hD_pos : 0 < D := dist_pos.mpr fun e =>
      (show (0 : Fin 4) ≠ 2 by omega) (cw_ij (by omega) hw e)
    have hle' : ∀ i j,
      dist (w i) (w j) ≤ D := fun i j =>
        by have h : dist (w i) (w j) ≤ Metric.diam (convexHull ℝ (Set.range w)) :=
          hle i j; rwa [hD] at h
    have d1 : Metric.diam (tri (w 0) (w 1) (w 2)) = D := by
      rw [dm_tr, dist_comm (w 2) (w 0)]
      exact le_antisymm (max_le (hle' 0 1) (max_le (hle' 1 2) le_rfl))
        ((le_max_right _ _).trans (le_max_right _ _))
    have d2 : Metric.diam (tri (w 0) (w 2) (w 3)) = D := by
      rw [dm_tr]; exact max_eq_left (max_le (hle' 2 3) (hle' 3 0))
    have hall := ((TriCut.single hD_pos c1.ne' d1).append
      (TriCut.single hD_pos c2.ne' d2) hdisj).cg_s hunion
    exact od_has hall.toHasOfDiam
  obtain ⟨v, hv, rfl⟩ := cw_ng (by omega) hP
  let rot (s : ℕ) (t : Fin 4) : Plane := v ⟨(t.1 + s) % 4, Nat.mod_lt _ (by omega)⟩
  have hrot_r : ∀ s : ℕ, s < 4 → Set.range (rot s) = Set.range v := fun s hs => by
    ext z; simp only [rot, Set.mem_range]
    exact ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨i, hi⟩ =>
      ⟨⟨(i.1 + 4 - s) % 4, Nat.mod_lt _ (by omega)⟩, by
        rw [← hi]; congr 1; apply Fin.ext; dsimp
        rw [Nat.mod_add_mod, show i.1 + 4 - s + s = i.1 + 4 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt i.2]⟩⟩
  obtain ⟨hle, hcases⟩ := qd_dm hv
  set D := Metric.diam (convexHull ℝ (Set.range v))
  by_cases hd02 : D = dist (v 0) (v 2)
  · exact ⟨2, by omega, by omega, hdiag v hv hd02⟩
  · by_cases hd13 : D = dist (v 1) (v 3)
    · have := hdiag (rot 1) (cw_r (by omega) hv 1) (by rw [hrot_r 1 (by omega)]; exact hd13)
      rw [hrot_r 1 (by omega)] at this; exact ⟨2, by omega, by omega, this⟩
    · have hac_lt : dist (v 0) (v 2) < D := lt_of_le_of_ne (hle 0 2) (Ne.symm hd02)
      have hbd_lt : dist (v 1) (v 3) < D := lt_of_le_of_ne (hle 1 3) (Ne.symm hd13)
      have hrun : ∀ s : ℕ, (hs : s < 4) → D = dist (rot s 0) (rot s 1) →
          dist (rot s 0) (rot s 2) < D → dist (rot s 1) (rot s 3) < D →
          ∃ m, 1 ≤ m ∧ m ≤ 4 ∧ HasEquidiameterTriangulation (convexHull ℝ (Set.range v)) m := by
        intro s hs h1 h2 h3
        have hr := hrot_r s hs
        obtain ⟨m, a, b, hm⟩ := hside (rot s) (cw_r (by omega) hv s)
          (by rw [hr]; exact h1) (by rw [hr]; exact h2) (by rw [hr]; exact h3)
        rw [hr] at hm; exact ⟨m, a, b, hm⟩
      rcases hcases with h | h | h | h | h | h
      · exact False.elim (hd02 h)
      · exact False.elim (hd13 h)
      · exact hrun 0 (by omega) h hac_lt hbd_lt
      · exact hrun 1 (by omega) h hbd_lt (by rw [dist_comm]; exact hac_lt)
      · exact hrun 2 (by omega) h (by rw [dist_comm]; exact hac_lt) (by rw [dist_comm]; exact
          hbd_lt)
      · exact hrun 3 (by omega) h (by rw [dist_comm]; exact hbd_lt) hac_lt
private lemma q2_iff {v : Fin 4 → Plane} (hv : iCW v) :
    let P := convexHull ℝ (Set.range v); let D := Metric.diam P
    HasEquidiameterTriangulation P 2 ↔
      D = dist (v 0) (v 2) ∨ D = dist (v 1) (v 3) ∨
      ∃ i j : Fin 4, i ≠ j ∧
        dist (v i) (v (cNx i)) = D ∧
        dist (v j) (v (cNx j)) = D := by
  intro P D
  obtain ⟨hle, _⟩ := qd_dm hv; have hinj := cw_ij (by omega) hv
  have hD_pos : 0 < D := lt_of_lt_of_le
    (dist_pos.mpr fun e => (show (0 : Fin 4) ≠ 1 by omega) (hinj e)) (hle 0 1)
  have hsplit02 : max (dist (v 0) (v 1)) (max (dist (v 1) (v 2)) (dist (v 2) (v 0))) = D →
      max (dist (v 0) (v 2)) (max (dist (v 2) (v 3)) (dist (v 3) (v 0))) = D →
      HasEquidiameterTriangulation P 2 := fun d1 d2 => by
    obtain ⟨c1, c2, hdisj, hu⟩ := qd_sp hv
    exact od_has
      (((TriCut.single hD_pos c1.ne' ((dm_tr ..).trans d1)).append
        (TriCut.single hD_pos c2.ne' ((dm_tr ..).trans d2)) hdisj).cg_s
          hu).toHasOfDiam
  have hsplit13 : max (dist (v 1) (v 2)) (max (dist (v 2) (v 3)) (dist (v 3) (v 1))) = D →
      max (dist (v 1) (v 3)) (max (dist (v 3) (v 0)) (dist (v 0) (v 1))) = D →
      HasEquidiameterTriangulation P 2 := fun d1 d2 => by
    obtain ⟨c1, c2, hdisj, hu⟩ := qd_sp (cw_r (by omega) hv 1)
    have hrange : (Set.range fun i : Fin 4 => v ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩) =
        Set.range v := by
      ext z; simp only [Set.mem_range]
      exact ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨i, hi⟩ =>
        ⟨⟨(i.1 + 3) % 4, Nat.mod_lt _ (by omega)⟩, by rw [← hi]; congr 1; fin_cases i <;> rfl⟩⟩
    rw [hrange] at hu
    exact od_has
      (((TriCut.single hD_pos c1.ne' ((dm_tr ..).trans d1)).append
        (TriCut.single hD_pos c2.ne' ((dm_tr ..).trans d2)) hdisj).cg_s
          hu).toHasOfDiam
  have hmax_eq : ∀ x y z : ℝ, x ≤ D → y ≤ D → z ≤ D → (x = D ∨ y = D ∨ z = D) →
      max x (max y z) = D := fun x y z hx hy hz hor =>
    le_antisymm (max_le hx (max_le hy hz)) (by
      rcases hor with rfl | rfl | rfl
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _))
  constructor
  · rintro ⟨T, r, _, hnd, hpw, hunion, hdiam⟩
    choose a b c hnc hTeq using hnd
    have hcr : ∀ k, cross (a k) (b k) (c k) ≠ 0 := fun k => (nt_c _ _ _).mp (hnc k)
    have hpw' : Pairwise (fun k l =>
        Disjoint (interior (tri (a k) (b k) (c k))) (interior (tri (a l) (b l) (c l)))) :=
      fun k l hne => by
        have h0 : Disjoint (interior (T k)) (interior (T l)) := hpw hne
        rwa [hTeq k, hTeq l] at h0
    have hu' : (⋃ k, tri (a k) (b k) (c k)) = P := by
      rw [← hunion]; exact Set.iUnion_congr fun k => (hTeq k).symm
    have hinV : ∀ k : Fin 2, a k ∈ Set.range v ∧ b k ∈ Set.range v ∧ c k ∈ Set.range v := by
      intro k
      have hone : ∀ p : Plane, (p = a k ∨ p = b k ∨ p = c k) → p ∈ Set.range v := fun p hp => by
        by_contra hnot
        have := st_lb (by omega) hv a b c hcr hpw' hu' {p}
          (fun s hs => by rw [Finset.mem_singleton.mp hs]; exact ⟨hnot, k, hp⟩)
        simp at this
      exact ⟨hone _ (Or.inl rfl), hone _ (Or.inr (Or.inl rfl)), hone _ (Or.inr (Or.inr rfl))⟩
    have homit : ∀ k : Fin 2, ∃ idx : Fin 4,
        tri (a k) (b k) (c k) = convexHull ℝ (Set.range fun j : Fin 4 =>
          @ite _ (j = idx) (Classical.propDecidable _) (v (cNx idx)) (v j)) := by
      intro k
      obtain ⟨⟨ia, ea⟩, ⟨ib, eb⟩, ⟨ic, ec⟩⟩ := hinV k
      have hab : ia ≠ ib := fun e => hcr k (by rw [← ea, ← eb, e]; unfold cross; ring)
      have hac : ia ≠ ic := fun e => hcr k (by rw [← ea, ← ec, e]; unfold cross; ring)
      have hbc : ib ≠ ic := fun e => hcr k (by rw [← eb, ← ec, e]; unfold cross; ring)
      have hcard : ((Finset.univ : Finset (Fin 4)) \ {ia, ib, ic}).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_fin,
          Finset.card_insert_of_notMem (by simp [hab, hac]),
          Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
      obtain ⟨idx, hidx⟩ := Finset.card_eq_one.mp hcard
      have hmem_iff : ∀ j : Fin 4, j ≠ idx ↔ (j = ia ∨ j = ib ∨ j = ic) := fun j => by
        have : j ∈ (Finset.univ : Finset (Fin 4)) \ {ia, ib, ic} ↔ j = idx := by
          rw [hidx, Finset.mem_singleton]
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at this
        exact ⟨fun hne => by_contra fun h => hne (this.mp h), fun h e => (this.mpr e) h⟩
      refine ⟨idx, ?_⟩
      unfold tri; congr 1; ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, ← ea, ← eb, ← ec]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨ia, by rw [if_neg ((hmem_iff ia).mpr (Or.inl rfl))]⟩
        · exact ⟨ib, by rw [if_neg ((hmem_iff ib).mpr (Or.inr (Or.inl rfl)))]⟩
        · exact ⟨ic, by rw [if_neg ((hmem_iff ic).mpr (Or.inr (Or.inr rfl)))]⟩
      · rintro ⟨j, rfl⟩
        by_cases hj : j = idx
        · rw [if_pos hj]
          rcases (hmem_iff _).mp (cN_ne (by omega) idx) with h | h | h <;> simp [h]
        · rw [if_neg hj]; rcases (hmem_iff j).mp hj with h | h | h <;> simp [h]
    obtain ⟨m0, hm0⟩ := homit 0; obtain ⟨m1, hm1⟩ := homit 1
    let subTri : Fin 4 → Set Plane
      | 0 => tri (v 1) (v 2) (v 3)
      | 1 => tri (v 0) (v 2) (v 3)
      | 2 => tri (v 0) (v 1) (v 3)
      | 3 => tri (v 0) (v 1) (v 2)
    have hsub_eq : ∀ idx : Fin 4,
        convexHull ℝ (Set.range fun j : Fin 4 =>
          @ite _ (j = idx) (Classical.propDecidable _) (v (cNx idx)) (v j)) =
        subTri idx := fun idx => by
      unfold subTri tri
      have hsub_aux : ∀ idx : Fin 4,
          (Set.range fun j : Fin 4 =>
            @ite _ (j = idx) (Classical.propDecidable _) (v (cNx idx)) (v j)) =
          match idx with
          | 0 => {v 1, v 2, v 3} | 1 => {v 0, v 2, v 3}
          | 2 => {v 0, v 1, v 3} | 3 => {v 0, v 1, v 2} := fun idx => by
        ext z; simp only [Set.mem_range]
        rcases f4c idx with rfl | rfl | rfl | rfl <;>
          refine ⟨fun ⟨j, hj⟩ => by
            rw [← hj]; rcases f4c j with rfl | rfl | rfl | rfl <;> simp [cNx], ?_⟩
        · rintro (rfl | rfl | rfl); exacts [⟨1, by simp⟩, ⟨2, by simp⟩, ⟨3, by simp⟩]
        · rintro (rfl | rfl | rfl); exacts [⟨0, by simp⟩, ⟨2, by simp⟩, ⟨3, by simp⟩]
        · rintro (rfl | rfl | rfl); exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨3, by simp⟩]
        · rintro (rfl | rfl | rfl); exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩]
      rcases f4c idx with rfl | rfl | rfl | rfl
      · exact congrArg (convexHull ℝ) (hsub_aux 0)
      · exact congrArg (convexHull ℝ) (hsub_aux 1)
      · exact congrArg (convexHull ℝ) (hsub_aux 2)
      · exact congrArg (convexHull ℝ) (hsub_aux 3)
    have hd0 : Metric.diam (subTri m0) = r := by
      rw [← hsub_eq, ← hm0, show tri (a 0) (b 0) (c 0) = T 0 from (hTeq 0).symm]; exact hdiam 0
    have hd1 : Metric.diam (subTri m1) = r := by
      rw [← hsub_eq, ← hm1, show tri (a 1) (b 1) (c 1) = T 1 from (hTeq 1).symm]; exact hdiam 1
    have hnot_adj : ∀ i j : Fin 4,
        Disjoint (interior (subTri i)) (interior (subTri j)) →
        (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by
      intro i j hdj
      have hsame : ∀ k : Fin 4,
        ¬ Disjoint (interior (subTri k)) (interior (subTri k)) := fun k => by
        have hne : (interior (subTri k)).Nonempty := by
          rcases f4c k with rfl | rfl | rfl | rfl
          · exact int_tri_ne (hv 1 2 3 f4_12 f4_23).ne'
          · exact int_tri_ne (hv 0 2 3 f4_02 f4_23).ne'
          · exact int_tri_ne (hv 0 1 3 f4_01 f4_13).ne'
          · exact int_tri_ne (hv 0 1 2 f4_01 f4_12).ne'
        intro hd; obtain ⟨q, hq⟩ := hne; exact Set.disjoint_left.mp hd hq hq
      have hadj_ov : ∀ w : Fin 4 → Plane, iCW w →
          ¬ Disjoint (interior (tri (w 0) (w 1) (w 2))) (interior (tri (w 1) (w 2) (w 3))) := by
        intro w hw hd
        have cA : 0 < cross (w 1) (w 3) (w 0) :=
          by rw [cr_cyc]; exact hw 0 1 3 f4_01 f4_13
        have cC : cross (w 1) (w 3) (w 2) < 0 := by
          rw [cs12]; linarith [hw 1 2 3 f4_12 f4_23]
        have cB : cross (w 0) (w 2) (w 1) < 0 := by
          rw [cs12]; linarith [hw 0 1 2 f4_01 f4_12]
        have cD : 0 < cross (w 0) (w 2) (w 3) := hw 0 2 3 f4_02 f4_23
        let s := cross (w 1) (w 3) (w 0) / (cross (w 1) (w 3) (w 0) - cross (w 1) (w 3) (w 2))
        let t := (-cross (w 0) (w 2) (w 1)) / (cross (w 0) (w 2) (w 3) - cross (w 0) (w 2) (w 1))
        have hs0 : 0 < s := div_pos cA (by linarith)
        have hs1 : s < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have ht0 : 0 < t := div_pos (by linarith) (by linarith)
        have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have hXeq : lerp (w 0) (w 2) s = lerp (w 1) (w 3) t := by
          have hden : cross (w 1) (w 3) (w 0) - cross (w 1) (w 3) (w 2) =
              cross (w 0) (w 2) (w 3) - cross (w 0) (w 2) (w 1) := by unfold cross; ring
          have h1 : cross (w 1) (w 3) (w 0) - cross (w 1) (w 3) (w 2) ≠ 0 := by linarith
          apply pt_ext <;> simp only [lerp, px_add, py_add, px_smul, py_smul, s, t, ← hden] <;>
            field_simp <;> unfold cross <;> ring
        let q := (1 / 3 : ℝ) • w 1 + (1 / 3 : ℝ) • w 2 + (1 / 3 : ℝ) • lerp (w 0) (w 2) s
        have hq1 : q ∈ interior (tri (w 0) (w 1) (w 2)) := by
          have hsum : ((1 - s) / 3) + (1 / 3 : ℝ) + ((1 + s) / 3) = 1 := by ring
          have heq : q = ((1 - s) / 3) • w 0 + (1 / 3 : ℝ) • w 1 + ((1 + s) / 3) • w 2 := by
            simp only [q, lerp]; module
          rw [it_pos (hw 0 1 2 f4_01 f4_12), heq]
          have hc := hw 0 1 2 f4_01 f4_12
          refine ⟨?_, ?_, ?_⟩
          · rw [cr_br _ _ _ _ _ _ _ _ hsum, show cross (w 1) (w 2) (w 0) = _ from cr_cyc ..,
              show cross (w 1) (w 2) (w 1) = 0 by exact cz1 _ _,
              show cross (w 1) (w 2) (w 2) = 0 by exact cz2 _ _]
            linarith [mul_pos (show 0 < (1 - s) / 3 by linarith) hc]
          · rw [cr_br _ _ _ _ _ _ _ _ hsum, show cross (w 2) (w 0) (w 1) = _ from
              (cr_cyc ..).symm,
              show cross (w 2) (w 0) (w 0) = 0 by exact cz2 _ _,
              show cross (w 2) (w 0) (w 2) = 0 by exact cz1 _ _]; linarith
          · rw [cr_br _ _ _ _ _ _ _ _ hsum,
              show cross (w 0) (w 1) (w 0) = 0 by exact cz1 _ _,
              show cross (w 0) (w 1) (w 1) = 0 by exact cz2 _ _]
            linarith [mul_pos (show 0 < (1 + s) / 3 by linarith) hc]
        have hq2 : q ∈ interior (tri (w 1) (w 2) (w 3)) := by
          have hsum : ((2 - t) / 3) + (1 / 3 : ℝ) + (t / 3) = 1 := by ring
          have heq : q = ((2 - t) / 3) • w 1 + (1 / 3 : ℝ) • w 2 + (t / 3) • w 3 := by
            simp only [q]; rw [hXeq]; simp only [lerp]; module
          rw [it_pos (hw 1 2 3 f4_12 f4_23), heq]
          have hc := hw 1 2 3 f4_12 f4_23
          refine ⟨?_, ?_, ?_⟩
          · rw [cr_br _ _ _ _ _ _ _ _ hsum, show cross (w 2) (w 3) (w 1) = _ from cr_cyc ..,
              show cross (w 2) (w 3) (w 2) = 0 by exact cz1 _ _,
              show cross (w 2) (w 3) (w 3) = 0 by exact cz2 _ _]
            linarith [mul_pos (show 0 < (2 - t) / 3 by linarith) hc]
          · rw [cr_br _ _ _ _ _ _ _ _ hsum, show cross (w 3) (w 1) (w 2) = _ from
              (cr_cyc ..).symm,
              show cross (w 3) (w 1) (w 1) = 0 by exact cz2 _ _,
              show cross (w 3) (w 1) (w 3) = 0 by exact cz1 _ _]; linarith
          · rw [cr_br _ _ _ _ _ _ _ _ hsum,
              show cross (w 1) (w 2) (w 1) = 0 by exact cz1 _ _,
              show cross (w 1) (w 2) (w 2) = 0 by exact cz2 _ _]
            linarith [mul_pos (show 0 < t / 3 by linarith) hc]
        exact Set.disjoint_left.mp hd hq1 hq2
      have o30 := hadj_ov v hv
      have o01 : ¬ Disjoint (interior (subTri 0)) (interior (subTri 1)) := by
        have := hadj_ov _ (cw_r (by omega) hv 1)
        change ¬ Disjoint (interior (tri (v 1) (v 2) (v 3)))
          (interior (tri (v 2) (v 3) (v 0))) at this
        rwa [tr_cy (v 0) (v 2) (v 3)] at this
      have o12 : ¬ Disjoint (interior (subTri 1)) (interior (subTri 2)) := by
        have := hadj_ov _ (cw_r (by omega) hv 2)
        change ¬ Disjoint (interior (tri (v 2) (v 3) (v 0)))
          (interior (tri (v 3) (v 0) (v 1))) at this
        rwa [tr_cy (v 0) (v 2) (v 3), ← tr_cy (v 3) (v 0) (v 1)] at this
      have o23 : ¬ Disjoint (interior (subTri 2)) (interior (subTri 3)) := by
        have := hadj_ov _ (cw_r (by omega) hv 3)
        change ¬ Disjoint (interior (tri (v 3) (v 0) (v 1)))
          (interior (tri (v 0) (v 1) (v 2))) at this
        rwa [← tr_cy (v 3) (v 0) (v 1)] at this
      rcases f4c i with rfl | rfl | rfl | rfl <;> rcases f4c j with rfl | rfl | rfl | rfl
      · exact False.elim (hsame 0 hdj)
      · exact False.elim (o01 hdj)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact False.elim (o30 hdj.symm)
      · exact False.elim (o01 hdj.symm)
      · exact False.elim (hsame 1 hdj)
      · exact False.elim (o12 hdj)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · exact False.elim (o12 hdj.symm)
      · exact False.elim (hsame 2 hdj)
      · exact False.elim (o23 hdj)
      · exact False.elim (o30 hdj)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact False.elim (o23 hdj.symm)
      · exact False.elim (hsame 3 hdj)
    have hdj01 : Disjoint (interior (subTri m0)) (interior (subTri m1)) := by
      have h01 : Disjoint (interior (tri (a 0) (b 0) (c 0))) (interior (tri (a 1) (b 1) (c 1))) :=
        hpw' (show (0 : Fin 2) ≠ 1 by omega)
      rwa [hm0, hm1, hsub_eq, hsub_eq] at h01
    have hfin_gen : ∀ (w : Fin 4 → Plane), iCW w →
        Metric.diam (convexHull ℝ (Set.range w)) = D →
        (∀ a b, dist (w a) (w b) ≤ D) →
        Metric.diam (tri (w 0) (w 1) (w 2)) = r →
        Metric.diam (tri (w 0) (w 2) (w 3)) = r →
        D = dist (w 0) (w 2) ∨ D = dist (w 1) (w 3) ∨
        ∃ i j : Fin 4, i ≠ j ∧ dist (w i) (w (cNx i)) = D ∧
          dist (w j) (w (cNx j)) = D := fun w hw hDw hlew e1 e2 => by
      by_cases h13 : D = dist (w 1) (w 3)
      · exact .inr (.inl h13)
      · by_cases h02 : D = dist (w 0) (w 2)
        · exact .inl h02
        · rw [dm_tr] at e1 e2
          obtain ⟨_, hcs⟩ := qd_dm hw; rw [hDw] at hcs
          have hr1 : r ≤ D := by
            rw [← e1, dist_comm (w 2) (w 0)]
            exact max_le (hlew 0 1) (max_le (hlew 1 2) (hlew 0 2))
          have hr2 : r ≤ D := by
            rw [← e2]; exact max_le (hlew 0 2) (max_le (hlew 2 3) (hlew 3 0))
          have hrD : r = D := by
            rcases hcs with h | h | h | h | h | h
            · exact (h02 h).elim
            · exact (h13 h).elim
            · exact le_antisymm hr1 (by rw [← e1, h]; exact le_max_left _ _)
            · exact le_antisymm hr1
                (by rw [← e1, h]; exact le_max_of_le_right (le_max_left _ _))
            · exact le_antisymm hr2
                (by rw [← e2, h]; exact le_max_of_le_right (le_max_left _ _))
            · exact le_antisymm hr2
                (by rw [← e2, h]; exact le_max_of_le_right (le_max_right _ _))
          rw [hrD, dist_comm (w 2) (w 0)] at e1; rw [hrD] at e2
          have s1 : dist (w 0) (w 1) = D ∨ dist (w 1) (w 2) = D := by
            rcases max_choice (dist (w 0) (w 1))
              (max (dist (w 1) (w 2)) (dist (w 0) (w 2))) with c | c
            · exact .inl (c.symm.trans e1)
            · rcases max_choice (dist (w 1) (w 2)) (dist (w 0) (w 2)) with c2 | c2
              · exact .inr (c2.symm.trans (c.symm.trans e1))
              · exact (h02 (c2.symm.trans (c.symm.trans e1)).symm).elim
          have s2 : dist (w 2) (w 3) = D ∨ dist (w 3) (w 0) = D := by
            rcases max_choice (dist (w 0) (w 2))
              (max (dist (w 2) (w 3)) (dist (w 3) (w 0))) with c | c
            · exact (h02 (c.symm.trans e2).symm).elim
            · rcases max_choice (dist (w 2) (w 3)) (dist (w 3) (w 0)) with c2 | c2
              · exact .inl (c2.symm.trans (c.symm.trans e2))
              · exact .inr (c2.symm.trans (c.symm.trans e2))
          refine .inr (.inr ?_)
          rcases s1 with g1 | g1 <;> rcases s2 with g2 | g2
          · exact ⟨0, 2, nofun, g1, g2⟩
          · exact ⟨0, 3, nofun, g1, g2⟩
          · exact ⟨1, 2, nofun, g1, g2⟩
          · exact ⟨1, 3, nofun, g1, g2⟩
    have hfinish02 := hfin_gen v hv rfl hle
    have hfinish13 : Metric.diam (subTri 0) = r → Metric.diam (subTri 2) = r →
        D = dist (v 0) (v 2) ∨ D = dist (v 1) (v 3) ∨
        ∃ i j : Fin 4, i ≠ j ∧ dist (v i) (v (cNx i)) = D ∧
          dist (v j) (v (cNx j)) = D := fun e1 e2 => by
      let w : Fin 4 → Plane := fun i => v ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩
      have hrw : Set.range w = Set.range v := Set.ext fun z =>
        ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩, fun ⟨i, hi⟩ => ⟨⟨(i.1 + 3) % 4, Nat.mod_lt _ (by omega)⟩,
          by rw [← hi]; rcases f4c i with rfl | rfl | rfl | rfl <;> rfl⟩⟩
      have e2' : Metric.diam (tri (w 0) (w 2) (w 3)) = r := by
        change Metric.diam (tri (v 1) (v 3) (v 0)) = r; rwa [tr_cy (v 0) (v 1) (v 3)]
      rcases hfin_gen w (cw_r (by omega) hv 1) (by rw [hrw]) (fun a b => hle _ _) e1 e2' with
        h | h | ⟨i, j, hij, hi, hj⟩
      · exact .inr (.inl h)
      · exact .inl (h.trans (dist_comm _ _))
      · have hc_inj : cNx i ≠ cNx j := fun e => hij (by
          rcases f4c i with rfl | rfl | rfl | rfl <;>
            rcases f4c j with rfl | rfl | rfl | rfl <;> cases e <;> rfl)
        refine .inr (.inr ⟨cNx i, cNx j, hc_inj, ?_, ?_⟩)
        · rcases f4c i with rfl | rfl | rfl | rfl <;> exact hi
        · rcases f4c j with rfl | rfl | rfl | rfl <;> exact hj
    rcases hnot_adj m0 m1 hdj01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hfinish02 hd1 hd0
    · exact hfinish02 hd0 hd1
    · exact hfinish13 hd0 hd1
    · exact hfinish13 hd1 hd0
  · rintro (h02 | h13 | ⟨i, j, hij, hi, hj⟩)
    · exact hsplit02 (hmax_eq _ _ _ (hle 0 1) (hle 1 2) (hle 2 0)
        (Or.inr (Or.inr (by rw [dist_comm]; exact h02.symm))))
        (hmax_eq _ _ _ (hle 0 2) (hle 2 3) (hle 3 0) (Or.inl h02.symm))
    · exact hsplit13 (hmax_eq _ _ _ (hle 1 2) (hle 2 3) (hle 3 1)
        (Or.inr (Or.inr (by rw [dist_comm]; exact h13.symm))))
        (hmax_eq _ _ _ (hle 1 3) (hle 3 0) (hle 0 1) (Or.inl h13.symm))
    · have h02_ok : (dist (v 0) (v 1) = D ∨ dist (v 1) (v 2) = D) →
          (dist (v 2) (v 3) = D ∨ dist (v 3) (v 0) = D) → HasEquidiameterTriangulation P 2 :=
        fun g1 g2 => hsplit02
          (hmax_eq _ _ _ (hle 0 1) (hle 1 2) (hle 2 0) (g1.elim Or.inl (Or.inr ∘ Or.inl)))
          (hmax_eq _ _ _ (hle 0 2) (hle 2 3) (hle 3 0) (Or.inr (g2.elim Or.inl Or.inr)))
      have h13_ok : (dist (v 1) (v 2) = D ∨ dist (v 2) (v 3) = D) →
          (dist (v 3) (v 0) = D ∨ dist (v 0) (v 1) = D) → HasEquidiameterTriangulation P 2 :=
        fun g1 g2 => hsplit13
          (hmax_eq _ _ _ (hle 1 2) (hle 2 3) (hle 3 1) (g1.elim Or.inl (Or.inr ∘ Or.inl)))
          (hmax_eq _ _ _ (hle 1 3) (hle 3 0) (hle 0 1) (Or.inr (g2.elim Or.inl Or.inr)))
      rcases f4c i with rfl | rfl | rfl | rfl <;> rcases f4c j with rfl | rfl | rfl | rfl
      any_goals exact (hij rfl).elim
      · exact h13_ok (Or.inl hj) (Or.inr hi)
      · exact h02_ok (Or.inl hi) (Or.inl hj)
      · exact h02_ok (Or.inl hi) (Or.inr hj)
      · exact h13_ok (Or.inl hi) (Or.inr hj)
      · exact h02_ok (Or.inr hi) (Or.inl hj)
      · exact h02_ok (Or.inr hi) (Or.inr hj)
      · exact h02_ok (Or.inl hj) (Or.inl hi)
      · exact h02_ok (Or.inr hj) (Or.inl hi)
      · exact h13_ok (Or.inr hi) (Or.inl hj)
      · exact h02_ok (Or.inl hj) (Or.inr hi)
      · exact h02_ok (Or.inr hj) (Or.inr hi)
      · exact h13_ok (Or.inr hj) (Or.inl hi)
private lemma deq_hull {p q₀ : Plane} {D : ℝ} {S : Set Plane}
    (hb : ∀ w ∈ S, dist p w ≤ D) (hu : ∀ w ∈ S, dist p w = D → w = q₀)
    {q : Plane} (hq : q ∈ convexHull ℝ S) (hd : dist p q = D) : q = q₀ := by
  have hconv : Convex ℝ {z : Plane | dist p z ≤ D ∧ (dist p z = D → z = q₀)} := by
    rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
    have htri : dist p (a • x + b • y) ≤ a * dist p x + b * dist p y := by
      have he : p - (a • x + b • y) = a • (p - x) + b • (p - y) := by
        calc p - (a • x + b • y) = (a + b) • p - (a • x + b • y) := by rw [hab, one_smul]
          _ = a • (p - x) + b • (p - y) := by module
      rw [dist_eq_norm, he]; refine (norm_add_le _ _).trans_eq ?_
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb, dist_eq_norm]
    have ma : 0 ≤ a * (D - dist p x) := mul_nonneg ha (sub_nonneg.mpr hx1)
    have mb : 0 ≤ b * (D - dist p y) := mul_nonneg hb (sub_nonneg.mpr hy1)
    have hid : a * dist p x + b * dist p y + a * (D - dist p x) + b * (D - dist p y) = D := by
      linear_combination D * hab
    refine ⟨htri.trans (by linarith), fun heq => ?_⟩
    by_cases ha0 : a = 0
    · subst ha0; simp only [zero_smul, zero_add] at hab heq ⊢
      rw [hab, one_smul] at heq ⊢; exact hy2 heq
    · by_cases hb0 : b = 0
      · subst hb0; simp only [zero_smul, add_zero] at hab heq ⊢
        rw [hab, one_smul] at heq ⊢; exact hx2 heq
      · have ex : dist p x = D := by
          have := (mul_eq_zero.mp (show a * (D - dist p x) = 0 by linarith)).resolve_left ha0
          linarith
        have ey : dist p y = D := by
          have := (mul_eq_zero.mp (show b * (D - dist p y) = 0 by linarith)).resolve_left hb0
          linarith
        change a • x + b • y = q₀; rw [hx2 ex, hy2 ey, ← add_smul, hab, one_smul]
  have hsub : S ⊆ {z : Plane | dist p z ≤ D ∧ (dist p z = D → z = q₀)} :=
    fun w hw => ⟨hb w hw, hu w hw⟩
  exact (convexHull_min hsub hconv hq).2 hd
private lemma tri_eq_mem {a b c u v w : Plane} (hcr : cross a b c ≠ 0)
    (heq : tri a b c = tri u v w) :
    cross u v w ≠ 0 ∧ (v = a ∨ v = b ∨ v = c) := by
  have hnd : cross u v w ≠ 0 := fun hc0 => by
    obtain ⟨o, ho⟩ := int_tri_ne hcr; rw [heq] at ho
    have hcol : Collinear ℝ ({u, v, w} : Set Plane) := by
      by_contra h; exact ((nt_c u v w).mp h) hc0
    rcases (collinear_iff_of_mem (Set.mem_insert u _)).mp hcol with ⟨dir, hdir⟩
    obtain ⟨r1, hr1⟩ := hdir v (by simp); obtain ⟨r2, hr2⟩ := hdir w (by simp)
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp isOpen_interior o ho
    by_cases hdz : dir = 0
    · have hv0 : v = u := by rw [hdz, smul_zero, zero_vadd] at hr1; exact hr1
      have hw0 : w = u := by rw [hdz, smul_zero, zero_vadd] at hr2; exact hr2
      have hsub : ∀ z ∈ tri u v w, z = u := fun z hz => by
        obtain ⟨f0, f1, f2, _, _, _, hfs, rfl⟩ := (mem_tri u v w z).mp hz
        rw [hv0, hw0, ← add_smul, ← add_smul, hfs, one_smul]
      have ho_eq := hsub o (interior_subset ho)
      have hbad := hsub (o + pt (η / 2) 0) (interior_subset (hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        have : ‖pt (η / 2) 0‖ = η / 2 := (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
          (by rw [nsq_eq]; simp [px_pt, py_pt])
        linarith)))
      have := congrArg px (hbad.trans ho_eq.symm); simp [px_add, px_pt] at this; linarith
    · have hnd_d : 0 < ‖dir‖ := norm_pos_iff.mpr hdz
      have hline : ∀ z ∈ tri u v w, cross u (u + dir) z = 0 := fun z hz => by
        obtain ⟨f0, f1, f2, _, _, _, hfs, rfl⟩ := (mem_tri u v w z).mp hz
        rw [cr_br _ _ _ _ _ f0 f1 f2 hfs, hr1, hr2]
        unfold cross; simp only [vadd_eq_add, px_add, py_add, px_smul, py_smul]; ring
      let δ := η / (2 * ‖dir‖); let o' := o + δ • pt (-py dir) (px dir)
      have hod : dist o' o < η := by
        have : dist o' o = η / 2 := (sq_eq_sq₀ dist_nonneg (by positivity)).mp (by
          rw [dsq_eq]; simp only [o', px_add, py_add, px_smul, py_smul, px_pt, py_pt]
          have hn' := nsq_eq dir; have := hnd_d.ne'
          calc (px o + δ * -py dir - px o) ^ 2 + (py o + δ * px dir - py o) ^ 2
              = δ ^ 2 * ‖dir‖ ^ 2 := by rw [hn']; ring
            _ = (η / 2) ^ 2 := by dsimp [δ]; field_simp)
        linarith
      have zo := hline o (interior_subset ho); have zo' := hline o' (interior_subset (hball hod))
      have : cross u (u + dir) o' = cross u (u + dir) o + δ * ‖dir‖ ^ 2 := by
        rw [nsq_eq]; simp only [o', cross, px_add, py_add, px_smul, py_smul, px_pt, py_pt]; ring
      linarith [mul_pos (show 0 < δ by positivity) (sq_pos_of_pos hnd_d)]
  refine ⟨hnd, ?_⟩
  by_contra hnv
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hv_eq⟩ :=
    (mem_tri a b c v).mp (heq.symm ▸ ct1)
  obtain ⟨ua, va, wa, hua, hva, hwa, hsa, ea⟩ :=
    (mem_tri u v w a).mp (heq ▸ ct0)
  obtain ⟨ub, vb, wb, hub, hvb, hwb, hsb, eb⟩ :=
    (mem_tri u v w b).mp (heq ▸ ct1)
  obtain ⟨uc, vc, wc, huc, hvc, hwc, hsc, ec⟩ :=
    (mem_tri u v w c).mp (heq ▸ ct2)
  have ma : 0 ≤ α * (1 - va) := mul_nonneg hα (by linarith)
  have mb : 0 ≤ β * (1 - vb) := mul_nonneg hβ (by linarith)
  have mc : 0 ≤ γ * (1 - vc) := mul_nonneg hγ (by linarith)
  have hid_d : 1 - (α * va + β * vb + γ * vc) =
      α * (1 - va) + β * (1 - vb) + γ * (1 - vc) := by linear_combination -hsum
  have hlt1 : α * va + β * vb + γ * vc < 1 := by
    refine lt_of_le_of_ne (by linarith) fun he1 => ?_
    by_cases hα0 : 0 < α
    · have hva1 : va = 1 := by
        have := (mul_eq_zero.mp (show α * (1 - va) = 0 by linarith)).resolve_left hα0.ne'; linarith
      exact hnv (Or.inl (by
        rw [ea, hva1, show ua = 0 by linarith, show wa = 0 by linarith]; simp))
    · by_cases hβ0 : 0 < β
      · have hvb1 : vb = 1 := by
          have := (mul_eq_zero.mp (show β * (1 - vb) = 0 by linarith)).resolve_left hβ0.ne'
          linarith
        exact hnv (Or.inr (Or.inl (by
          rw [eb, hvb1, show ub = 0 by linarith, show wb = 0 by linarith]; simp)))
      · have hγ0 : 0 < γ := by linarith
        have hvc1 : vc = 1 := by
          have := (mul_eq_zero.mp (show γ * (1 - vc) = 0 by linarith)).resolve_left hγ0.ne'
          linarith
        exact hnv (Or.inr (Or.inr (by
          rw [ec, hvc1, show uc = 0 by linarith, show wc = 0 by linarith]; simp)))
  let d := 1 - (α * va + β * vb + γ * vc)
  have hd : 0 < d := sub_pos.mpr hlt1
  let su := (α * ua + β * ub + γ * uc) / d
  let sw := (α * wa + β * wb + γ * wc) / d
  have hsw : sw = 1 - su := by
    have : su + sw = 1 := by
      dsimp only [su, sw, d]; rw [← add_div, div_eq_one_iff_eq hd.ne']
      linear_combination α * hsa + β * hsb + γ * hsc + hsum
    linarith
  have hvuw : v = su • u + sw • w := by
    have h1 : d • v = (α * ua + β * ub + γ * uc) • u + (α * wa + β * wb + γ * wc) • w := by
      dsimp only [d]; apply pt_ext
      · have h := congrArg px hv_eq; rw [ea, eb, ec] at h
        simp only [px_add, px_smul] at h ⊢; linear_combination h
      · have h := congrArg py hv_eq; rw [ea, eb, ec] at h
        simp only [py_add, py_smul] at h ⊢; linear_combination h
    simp only [su, sw, div_eq_inv_mul, mul_smul, ← smul_add, ← h1, inv_smul_smul₀ hd.ne']
  apply hnd; rw [hvuw, hsw]
  unfold cross; simp only [px_add, py_add, px_smul, py_smul]; ring
private noncomputable def q4V : Fin 4 → Plane
  | 0 => pt 0 0
  | 1 => pt 8 0
  | 2 => pt 7 3
  | 3 => pt 6 5
private lemma q4_uniq8 {p q : Plane}
    (hp : p ∈ convexHull ℝ (Set.range q4V)) (hq : q ∈ convexHull ℝ (Set.range q4V))
    (hdiamQ : Metric.diam (convexHull ℝ (Set.range q4V)) = 8)
    (hbddQ : Bornology.IsBounded (convexHull ℝ (Set.range q4V)))
    (hlt8 : ∀ i j : Fin 4, ¬ (i = 0 ∧ j = 1) → ¬ (i = 1 ∧ j = 0) → dist (q4V i) (q4V j) < 8)
    (hd : dist p q = 8) :
    (p = q4V 0 ∧ q = q4V 1) ∨ (p = q4V 1 ∧ q = q4V 0) := by
  let Q := convexHull ℝ (Set.range q4V)
  have hle8 : ∀ z ∈ Q, ∀ j : Fin 4, dist z (q4V j) ≤ 8 := fun z hz j =>
    hdiamQ ▸ Metric.dist_le_diam_of_mem hbddQ hz (subset_convexHull ℝ _ ⟨j, rfl⟩)
  have h23 : ∀ j : Fin 4, j ≠ 0 → j ≠ 1 → ∀ z ∈ Q, dist (q4V j) z < 8 :=
    fun j hj0 hj1 z hz => lt_of_le_of_lt ((dist_comm (q4V j) z).trans_le
      (dl_h (M := 79 / 10) (by
        rintro _ ⟨l, rfl⟩; refine le_of_not_gt fun h => ?_
        have hsq : (79 / 10 : ℝ) ^ 2 < dist (q4V l) (q4V j) ^ 2 :=
          (sq_lt_sq₀ (by norm_num) dist_nonneg).mpr h
        rcases f4c j with rfl | rfl | rfl | rfl
        · exact hj0 rfl
        · exact hj1 rfl
        · rcases f4c l with rfl | rfl | rfl | rfl <;>
            (rw [dsq_eq] at hsq; simp only [q4V, px_pt, py_pt] at hsq; norm_num at hsq)
        · rcases f4c l with rfl | rfl | rfl | rfl <;>
            (rw [dsq_eq] at hsq; simp only [q4V, px_pt, py_pt] at hsq; norm_num at hsq))
        hz)) (by norm_num)
  have hQ_y5 : ∀ z ∈ Q, 0 ≤ py z ∧ py z ≤ 5 := convexHull_min
    (by rintro _ ⟨j, rfl⟩; rcases f4c j with rfl | rfl | rfl | rfl <;>
      (change 0 ≤ py (q4V _) ∧ py (q4V _) ≤ 5; unfold q4V; norm_num [py_pt]))
    (fun x hx y hy s t hs ht hst =>
      ⟨add_nonneg (mul_nonneg hs hx.1) (mul_nonneg ht hy.1), by
        change s * py x + t * py y ≤ 5
        linarith [mul_nonneg hs (sub_nonneg.mpr hx.2), mul_nonneg ht (sub_nonneg.mpr hy.2)]⟩)
  have hnot01 : ∀ z ∈ Q, ¬ (dist z (q4V 0) = 8 ∧ dist z (q4V 1) = 8) :=
    fun z hz ⟨e0, e1⟩ => by
      have s0 : px z ^ 2 + py z ^ 2 = 64 := by
        have := congrArg (· ^ 2) e0; rw [dsq_eq] at this
        simp only [q4V, px_pt, py_pt, sub_zero] at this; linarith
      have s1 : (px z - 8) ^ 2 + py z ^ 2 = 64 := by
        have := congrArg (· ^ 2) e1; rw [dsq_eq] at this
        simp only [q4V, px_pt, py_pt, sub_zero] at this; linarith
      have hxz : px z = 4 := by linarith
      have hy2 : py z ^ 2 ≤ 25 := by
        have hy := hQ_y5 z hz
        linarith [mul_nonneg (sub_nonneg.mpr hy.2) (show 0 ≤ py z + 5 by linarith)]
      rw [hxz] at s0; linarith
  have hstep : ∀ i : Fin 4, (i = 0 ∨ i = 1) → ∀ z ∈ Q, dist (q4V i) z = 8 →
      z = q4V (1 - i) := fun i hi z hz hd' =>
    deq_hull
      (by rintro _ ⟨l, rfl⟩; exact hle8 _ (subset_convexHull ℝ _ ⟨i, rfl⟩) l)
      (by rintro _ ⟨l, rfl⟩ hl; rcases hi with rfl | rfl <;> rcases f4c l with rfl | rfl | rfl | rfl
          all_goals first | rfl | exact ((hlt8 _ _ (by rintro ⟨⟨⟩, ⟨⟩⟩)
            (by rintro ⟨⟨⟩, ⟨⟩⟩)).ne hl).elim)
      hz hd'
  by_cases hq0 : dist q (q4V 0) = 8
  · have hp0 : p = q4V 0 := deq_hull (by rintro _ ⟨l, rfl⟩; exact hle8 q hq l)
      (by rintro _ ⟨l, rfl⟩ hl; rcases f4c l with rfl | rfl | rfl | rfl
          · rfl
          · exact (hnot01 q hq ⟨hq0, hl⟩).elim
          · exact ((h23 2 (by omega) (by omega) q hq).ne (dist_comm q _ ▸ hl)).elim
          · exact ((h23 3 (by omega) (by omega) q hq).ne (dist_comm q _ ▸ hl)).elim)
      hp (dist_comm p q ▸ hd)
    exact Or.inl ⟨hp0, hstep 0 (Or.inl rfl) q hq (hp0 ▸ hd)⟩
  · have hp1 : p = q4V 1 := deq_hull (by rintro _ ⟨l, rfl⟩; exact hle8 q hq l)
      (by rintro _ ⟨l, rfl⟩ hl; rcases f4c l with rfl | rfl | rfl | rfl
          · exact (hq0 hl).elim
          · rfl
          · exact ((h23 2 (by omega) (by omega) q hq).ne (dist_comm q _ ▸ hl)).elim
          · exact ((h23 3 (by omega) (by omega) q hq).ne (dist_comm q _ ▸ hl)).elim)
      hp (dist_comm p q ▸ hd)
    exact Or.inr ⟨hp1, hstep 1 (Or.inr rfl) q hq (hp1 ▸ hd)⟩
private lemma q4_r_lt8 {r : ℝ} (hr_le8 : r ≤ 8) (a b c : Fin 3 → Plane)
    (hcr : ∀ k, cross (a k) (b k) (c k) ≠ 0)
    (hpw' : Pairwise fun k l =>
      Disjoint (interior (tri (a k) (b k) (c k))) (interior (tri (a l) (b l) (c l))))
    (hu' : (⋃ k, tri (a k) (b k) (c k)) = convexHull ℝ (Set.range q4V))
    (hdk : ∀ k, Metric.diam (tri (a k) (b k) (c k)) = r)
    (hdiamQ : Metric.diam (convexHull ℝ (Set.range q4V)) = 8)
    (hbddQ : Bornology.IsBounded (convexHull ℝ (Set.range q4V)))
    (hlt8 : ∀ i j : Fin 4, ¬ (i = 0 ∧ j = 1) → ¬ (i = 1 ∧ j = 0) → dist (q4V i) (q4V j) < 8) :
    r < 8 := by
  let Q := convexHull ℝ (Set.range q4V)
  have hQ_xy : ∀ z ∈ Q, 0 ≤ py z ∧ 0 ≤ px z ∧ px z ≤ 8 := convexHull_min
    (by rintro _ ⟨i, rfl⟩; rcases f4c i with rfl | rfl | rfl | rfl <;>
      (change 0 ≤ py (q4V _) ∧ 0 ≤ px (q4V _) ∧ px (q4V _) ≤ 8
       unfold q4V; norm_num [px_pt, py_pt]))
    (fun x hx y hy s t hs ht hst =>
      ⟨add_nonneg (mul_nonneg hs hx.1) (mul_nonneg ht hy.1),
       add_nonneg (mul_nonneg hs hx.2.1) (mul_nonneg ht hy.2.1), by
        change s * px x + t * px y ≤ 8
        linarith [mul_nonneg hs (sub_nonneg.mpr hx.2.2), mul_nonneg ht (sub_nonneg.mpr hy.2.2)]⟩)
  refine lt_of_le_of_ne hr_le8 fun hr8 => ?_
  have hAB : ∀ k : Fin 3, ∃ w ∈ Q, 0 < py w ∧ tri (a k) (b k) (c k) = tri (q4V 0) (q4V 1) w :=
    fun k => by
      have hsub : tri (a k) (b k) (c k) ⊆ Q := fun z hz => by
        change z ∈ convexHull ℝ _; rw [← hu']; exact Set.mem_iUnion.mpr ⟨k, hz⟩
      have haQ : a k ∈ Q := hsub ct0
      have hbQ : b k ∈ Q := hsub ct1
      have hcQ : c k ∈ Q := hsub ct2
      have hd8 : max (dist (a k) (b k)) (max (dist (b k) (c k)) (dist (c k) (a k))) = 8 := by
        rw [← dm_tr, hdk k, hr8]
      have hmk : ∀ x y z, tri (a k) (b k) (c k) = tri x y z → x ∈ Q → y ∈ Q → z ∈ Q →
          dist x y = 8 → ∃ w ∈ Q, 0 < py w ∧ tri (a k) (b k) (c k) = tri (q4V 0) (q4V 1) w := by
        intro x y z ht hx hy hz hd
        have hzy : ∀ t' : tri (a k) (b k) (c k) = tri (q4V 0) (q4V 1) z, 0 < py z := fun t' =>
          lt_of_le_of_ne (hQ_xy z hz).1 fun e => (tri_eq_mem (hcr k) t').1
            (by unfold q4V cross; simp only [px_pt, py_pt, ← e]; ring)
        rcases q4_uniq8 hx hy hdiamQ hbddQ hlt8 hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨z, hz, hzy ht, ht⟩
        · exact ⟨z, hz, hzy (ht.trans (tr_01 ..)), ht.trans (tr_01 ..)⟩
      rcases max_choice (dist (a k) (b k)) (max (dist (b k) (c k)) (dist (c k) (a k))) with g | g
      · exact hmk _ _ _ rfl haQ hbQ hcQ (g.symm.trans hd8)
      · rcases max_choice (dist (b k) (c k)) (dist (c k) (a k)) with g2 | g2
        · exact hmk _ _ _ (tr_cy ..).symm hbQ hcQ haQ (g2.symm.trans (g.symm.trans hd8))
        · exact hmk _ _ _ (tr_cy ..) hcQ haQ hbQ (g2.symm.trans (g.symm.trans hd8))
  obtain ⟨w0, hw0Q, hy0, ht0⟩ := hAB 0; obtain ⟨w1, hw1Q, hy1, ht1⟩ := hAB 1
  let ε := min (py w0 / 4) (py w1 / 4)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hin : ∀ w ∈ Q, 0 < py w → ε ≤ py w / 4 → pt 4 ε ∈ interior (tri (q4V 0) (q4V 1) w) :=
    fun w hw hyw hle => by
      have ⟨_, x1, x2⟩ := hQ_xy w hw
      have hcw : 0 < cross (q4V 0) (q4V 1) w := by
        unfold q4V cross; simp only [px_pt, py_pt]; linarith
      rw [it_pos hcw]; change 0 < _ ∧ 0 < _ ∧ 0 < _
      unfold q4V cross; simp only [px_pt, py_pt]
      exact ⟨by linarith [mul_nonneg x1 hε.le], by linarith [mul_nonneg (sub_nonneg.mpr x2) hε.le],
        by linarith⟩
  have hdj : Disjoint (interior (tri (a 0) (b 0) (c 0))) (interior (tri (a 1) (b 1) (c 1))) :=
    hpw' (show (0 : Fin 3) ≠ 1 by omega)
  rw [ht0, ht1] at hdj
  exact Set.disjoint_left.mp hdj (hin w0 hw0Q hy0 (min_le_left ..))
    (hin w1 hw1Q hy1 (min_le_right ..))
private lemma q4_seg_end {i : Fin 4} (hi0 : i ≠ 0) {u S₀ : Plane} {xs : ℝ}
    (hS : S₀ = pt xs 0) (hx0 : 0 < xs) (hx8 : xs < 8)
    (hs : u ∈ segment ℝ (q4V i) (q4V (cNx i))) (hne : u ≠ q4V i)
    (hv : u = S₀ ∨ u = q4V 0 ∨ u = q4V 1 ∨ u = q4V 2 ∨ u = q4V 3) :
    u = q4V (cNx i) := by
  obtain ⟨su, tu, hsu, htu, hstu, heq⟩ := hs
  have h0 : cross (q4V i) (q4V (cNx i)) u = 0 := by
    rw [← heq, show su = 1 - tu by linarith]
    unfold cross; simp only [px_add, py_add, px_smul, py_smul]; ring
  rcases hv with h | h | h | h | h
  · exfalso; rw [h, hS] at h0
    rcases f4c i with rfl | rfl | rfl | rfl
    · exact hi0 rfl
    · dsimp only [q4V, cNx, cross] at h0; norm_num [px_pt, py_pt] at h0; linarith only [h0, hx8]
    · dsimp only [q4V, cNx, cross] at h0; norm_num [px_pt, py_pt] at h0; linarith only [h0, hx8]
    · dsimp only [q4V, cNx, cross] at h0; norm_num [px_pt, py_pt] at h0; linarith only [h0, hx0]
  all_goals
    rw [h] at h0; rcases f4c i with rfl | rfl | rfl | rfl <;> first
      | exact (hi0 rfl).elim | exact h | exact (hne h).elim
      | (exfalso; dsimp only [q4V, cNx, cross] at h0; norm_num [px_pt, py_pt] at h0)
private lemma note1_rf :
    let Q := convexHull ℝ (Set.range q4V)
    IsConvexNGon 4 Q ∧
    (∀ m ≤ 3, ¬ HasEquidiameterTriangulation Q m) ∧
    minEquidiameterTriangles Q = 4 := by
  classical
  intro Q
  have hv : iCW q4V := fun ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ hij hjk => by
    rcases (show (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
        (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 3) by
      change i < j at hij; change j < k at hjk; omega) with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (simp only [q4V, cross, px_pt, py_pt]; norm_num)
  have hQ : IsConvexNGon 4 Q := ng_c (by omega) hv
  have hdsq : ∀ i j : Fin 4, dist (q4V i) (q4V j) ^ 2 =
      (px (q4V i) - px (q4V j)) ^ 2 + (py (q4V i) - py (q4V j)) ^ 2 :=
    fun _ _ => dsq_eq _ _
  have d01 : dist (q4V 0) (q4V 1) = 8 :=
    (sq_eq_sq₀ dist_nonneg (by norm_num)).mp (by rw [hdsq]; simp only [q4V, px_pt, py_pt]; norm_num)
  have d12 : dist (q4V 1) (q4V 2) ^ 2 = 10 := by
    rw [hdsq]; simp only [q4V, px_pt, py_pt]; norm_num
  have d23 : dist (q4V 2) (q4V 3) ^ 2 = 5 := by rw [hdsq]; simp only [q4V, px_pt, py_pt]; norm_num
  have d30 : dist (q4V 3) (q4V 0) ^ 2 = 61 := by
    rw [hdsq]; simp only [q4V, px_pt, py_pt]; norm_num
  have d02 : dist (q4V 0) (q4V 2) ^ 2 = 58 := by
    rw [hdsq]; simp only [q4V, px_pt, py_pt]; norm_num
  have d13 : dist (q4V 1) (q4V 3) ^ 2 = 29 := by
    rw [hdsq]; simp only [q4V, px_pt, py_pt]; norm_num
  have hlt8 : ∀ i j : Fin 4, ¬ (i = 0 ∧ j = 1) → ¬ (i = 1 ∧ j = 0) →
      dist (q4V i) (q4V j) < 8 := fun i j h1 h2 => by
    refine lt_of_not_ge fun hge => ?_
    have : (64 : ℝ) ≤ dist (q4V i) (q4V j) ^ 2 := by
      have h8 := (sq_le_sq₀ (show (0 : ℝ) ≤ 8 by norm_num) dist_nonneg).mpr hge; linarith
    have d0 : ∀ k, dist (q4V k) (q4V k) ^ 2 = 0 := fun k => by simp
    rcases f4c i with rfl | rfl | rfl | rfl <;> rcases f4c j with rfl | rfl | rfl | rfl
    · linarith only [this, d0 0]
    · exact h1 ⟨rfl, rfl⟩
    · linarith only [this, d02]
    · rw [dist_comm] at this; linarith only [this, d30]
    · exact h2 ⟨rfl, rfl⟩
    · linarith only [this, d0 1]
    · linarith only [this, d12]
    · linarith only [this, d13]
    · rw [dist_comm] at this; linarith only [this, d02]
    · rw [dist_comm] at this; linarith only [this, d12]
    · linarith only [this, d0 2]
    · linarith only [this, d23]
    · linarith only [this, d30]
    · rw [dist_comm] at this; linarith only [this, d13]
    · rw [dist_comm] at this; linarith only [this, d23]
    · linarith only [this, d0 3]
  have hdiamQ : Metric.diam Q = 8 := by
    obtain ⟨hle, hcs⟩ := qd_dm hv; change (∀ i j, dist (q4V i) (q4V j) ≤ Metric.diam Q) at hle
    have hge8 : 8 ≤ Metric.diam Q := d01 ▸ hle 0 1
    rcases hcs with h | h | h | h | h | h
    · linarith [hlt8 0 2 nofun nofun]
    · linarith [hlt8 1 3 nofun nofun]
    · exact h.trans d01
    · linarith [hlt8 1 2 nofun nofun]
    · linarith [hlt8 2 3 nofun nofun]
    · linarith [hlt8 3 0 nofun nofun]
  have hno : ∀ m ≤ 3, ¬ HasEquidiameterTriangulation Q m := by
    intro m hm3 hhas
    have hm2 : 2 ≤ m := ngon_lb (by omega) hQ hhas
    by_cases heq2 : m = 2
    · subst heq2
      rcases (q2_iff hv).mp hhas with h | h | ⟨i, j, hij, hi, hj⟩
      · change Metric.diam Q = _ at h; linarith [hlt8 0 2 nofun nofun]
      · change Metric.diam Q = _ at h; linarith [hlt8 1 3 nofun nofun]
      · change _ = Metric.diam Q at hi hj
        have h0 : ∀ k : Fin 4, dist (q4V k) (q4V (cNx k)) = Metric.diam Q →
            k = 0 := fun k hk => by
          fin_cases k
          · rfl
          · exfalso; dsimp [cNx] at hk; linarith [hlt8 1 2 nofun nofun]
          · exfalso; dsimp [cNx] at hk; linarith [hlt8 2 3 nofun nofun]
          · exfalso; dsimp [cNx] at hk; linarith [hlt8 3 0 nofun nofun]
        exact hij ((h0 i hi).trans (h0 j hj).symm)
    · have hm_eq : m = 3 := by omega
      subst hm_eq
      rcases hhas with ⟨T, r, hr, hnd, hpw, hunion, hdiam⟩
      choose a b c hnc hTeq using hnd
      have hcr : ∀ k, cross (a k) (b k) (c k) ≠ 0 := fun k => (nt_c _ _ _).mp (hnc k)
      have hpw' : Pairwise (fun k l =>
          Disjoint (interior (tri (a k) (b k) (c k))) (interior (tri (a l) (b l) (c l)))) :=
        fun k l hne => by
          have h0 : Disjoint (interior (T k)) (interior (T l)) := hpw hne
          rwa [hTeq k, hTeq l] at h0
      have hu' : (⋃ k, tri (a k) (b k) (c k)) = Q := by
        rw [← hunion]; exact Set.iUnion_congr fun k => (hTeq k).symm
      have hbddQ : Bornology.IsBounded Q := by
        rw [show Q = convexHull ℝ ((Finset.univ.image q4V : Finset Plane) : Set Plane) by
          simp [Q]]
        exact bd_hl _
      have hr_le8 : r ≤ 8 := by
        rw [← hdiam 0, ← hdiamQ]
        exact Metric.diam_mono (by rw [← hunion]; exact Set.subset_iUnion T 0) hbddQ
      have hr_lt8 : r < 8 := q4_r_lt8 hr_le8 a b c hcr hpw' hu'
        (fun k => by change Metric.diam (convexHull ℝ _) = r; rw [← hTeq k]; exact hdiam k)
        hdiamQ hbddQ hlt8
      obtain ⟨k0, _, S₀, w0, htk0, hw0v, rfl, hS0_seg, hS0_ne0⟩ :=
        ex_etri (by omega) hv a b c hcr hu' 0
      change S₀ ∈ segment ℝ (q4V 0) (q4V 1) at hS0_seg
      obtain ⟨s0, t0, hs0, ht0, hst0, hS0_eq⟩ := hS0_seg; let xs : ℝ := 8 * t0
      have hS0_pt : S₀ = pt xs 0 := by
        rw [← hS0_eq]; refine pt_ext ?_ ?_ <;>
          simp only [q4V, xs, px_pt, py_pt, px_add, py_add, px_smul, py_smul] <;> ring
      have hxs_pos : 0 < xs := lt_of_le_of_ne (by dsimp [xs]; positivity) fun e =>
        hS0_ne0 (by rw [hS0_pt, ← e]; rfl)
      have hdk0 : Metric.diam (tri (q4V 0) S₀ w0) = r := by
        rw [← htk0]; change Metric.diam (convexHull ℝ _) = r; rw [← hTeq k0]; exact hdiam k0
      have hxs_r : xs ≤ r := by
        have : dist (q4V 0) S₀ = xs := (sq_eq_sq₀ dist_nonneg hxs_pos.le).mp
          (by rw [hS0_pt, dsq_eq]; simp [q4V, px_pt, py_pt])
        rw [← this, ← hdk0, dm_tr]; exact le_max_left _ _
      have hxs_lt8 : xs < 8 := hxs_r.trans_lt hr_lt8
      have hS0_notV : S₀ ∉ Set.range q4V := by
        rintro ⟨i, hi⟩
        have hx := congrArg px hi; have hy := congrArg py hi
        rw [hS0_pt, px_pt] at hx; rw [hS0_pt, py_pt] at hy
        rcases f4c i with rfl | rfl | rfl | rfl <;>
          simp only [q4V, px_pt, py_pt] at hx hy <;> linarith
      have hS0_vert : S₀ = a k0 ∨ S₀ = b k0 ∨ S₀ = c k0 := (tri_eq_mem (hcr k0) htk0).2
      have hall_vert : ∀ k : Fin 3, ∀ p : Plane, (p = a k ∨ p = b k ∨ p = c k) →
          p = S₀ ∨ p = q4V 0 ∨ p = q4V 1 ∨ p = q4V 2 ∨ p = q4V 3 := by
        intro k p hp
        by_cases hpS : p = S₀
        · exact Or.inl hpS
        · by_cases hpV : p ∈ Set.range q4V
          · obtain ⟨i, rfl⟩ := hpV; rcases f4c i with rfl | rfl | rfl | rfl <;> simp
          · exfalso
            have hbound := st_lb (by omega) hv a b c hcr hpw' hu' {p, S₀}
              (fun s hs => by
                rcases Finset.mem_insert.mp hs with rfl | hs'
                · exact ⟨hpV, k, hp⟩
                · rw [Finset.mem_singleton.mp hs']; exact ⟨hS0_notV, k0, hS0_vert⟩)
            rw [Finset.card_pair hpS] at hbound; omega
      have hedge_full : ∀ i : Fin 4, i ≠ 0 →
          ∃ (k : Fin 3) (w : Plane),
            tri (a k) (b k) (c k) = tri (q4V i) (q4V (cNx i)) w ∧
            (w = S₀ ∨ w = q4V 0 ∨ w = q4V 1 ∨ w = q4V 2 ∨ w = q4V 3) ∧
            Metric.diam (tri (q4V i) (q4V (cNx i)) w) = r := by
        intro i hi0
        obtain ⟨k, _, u₂, w, htk, hwv, rfl, hu2s, hu2_ne⟩ :=
          ex_etri (by omega) hv a b c hcr hu' i
        have hdk : Metric.diam (tri (q4V i) u₂ w) = r := by
          rw [← htk]; change Metric.diam (convexHull ℝ _) = r; rw [← hTeq k]; exact hdiam k
        have hu2_v : u₂ = S₀ ∨ u₂ = q4V 0 ∨ u₂ = q4V 1 ∨
            u₂ = q4V 2 ∨ u₂ = q4V 3 :=
          hall_vert k u₂ (tri_eq_mem (hcr k) htk).2
        have hu2_eq := q4_seg_end hi0 hS0_pt hxs_pos hxs_lt8 hu2s hu2_ne hu2_v
        rw [hu2_eq] at htk hdk; exact ⟨k, w, htk, hall_vert k w hwv, hdk⟩
      obtain ⟨_, _, _, _, hdDA⟩ := hedge_full 3 (by omega)
      have hr2_ge61 : 61 ≤ r ^ 2 := by
        have hge : dist (q4V 3) (q4V 0) ≤ r := by rw [← hdDA, dm_tr]; exact le_max_left _ _
        calc (61 : ℝ) = dist (q4V 3) (q4V 0) ^ 2 := d30.symm
          _ ≤ r ^ 2 := sq_le_sq₀ dist_nonneg hr.le |>.mpr hge
      have hmax3_sq : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
          max x (max y z) = r → max (x ^ 2) (max (y ^ 2) (z ^ 2)) = r ^ 2 := by
        intro x y z hx hy hz h
        have hle : max (x ^ 2) (max (y ^ 2) (z ^ 2)) ≤ r ^ 2 := max_le
          ((sq_le_sq₀ hx hr.le).mpr (h ▸ le_max_left _ _))
          (max_le ((sq_le_sq₀ hy hr.le).mpr (h ▸ (le_max_left _ _).trans (le_max_right _ _)))
            ((sq_le_sq₀ hz hr.le).mpr (h ▸ (le_max_right _ _).trans (le_max_right _ _))))
        refine le_antisymm hle ?_
        rcases max_choice x (max y z) with c | c
        · rw [← h, c]; exact le_max_left _ _
        · rcases max_choice y z with c2 | c2
          · rw [← h, c, c2]; exact (le_max_left _ _).trans (le_max_right _ _)
          · rw [← h, c, c2]; exact (le_max_right _ _).trans (le_max_right _ _)
      have dS0_1 : dist S₀ (q4V 1) ^ 2 = (8 - xs) ^ 2 := by
        rw [hS0_pt, dsq_eq]; simp only [q4V, px_pt, py_pt]; ring
      have dS0_2 : dist S₀ (q4V 2) ^ 2 = (7 - xs) ^ 2 + 9 := by
        rw [hS0_pt, dsq_eq]; simp only [q4V, px_pt, py_pt]; ring
      have dS0_3 : dist S₀ (q4V 3) ^ 2 = (6 - xs) ^ 2 + 25 := by
        rw [hS0_pt, dsq_eq]; simp only [q4V, px_pt, py_pt]; ring
      have dS0_0 : dist (q4V 0) S₀ ^ 2 = xs ^ 2 := by
        rw [hS0_pt, dsq_eq]; simp only [q4V, px_pt, py_pt]; ring
      have hS0_2_lt : dist S₀ (q4V 2) ^ 2 < 58 := by
        rw [dS0_2]; linarith [sq_lt_sq' (show -(7 : ℝ) < 7 - xs by linarith) (by linarith)]
      obtain ⟨_, wBC, _, hwBC, hdBC⟩ := hedge_full 1 (by omega)
      change Metric.diam (tri (q4V 1) (q4V 2) wBC) = r at hdBC; rw [dm_tr] at hdBC
      have hsqBC := hmax3_sq _ _ _ dist_nonneg dist_nonneg dist_nonneg hdBC
      have hxs_quarter : xs < 1 / 4 := by
        rcases hwBC with e | e | e | e | e <;> rw [e] at hsqBC
        · rw [d12, dist_comm (q4V 2) S₀, dS0_1] at hsqBC
          have : (8 - xs) ^ 2 = r ^ 2 := by
            rcases max_choice (10 : ℝ) (max (dist S₀ (q4V 2) ^ 2) ((8 - xs) ^ 2)) with c | c
            · rw [c] at hsqBC; linarith
            · rw [c] at hsqBC; rcases max_choice (dist S₀ (q4V 2) ^ 2) ((8 - xs) ^ 2) with d | d
              · rw [d] at hsqBC; linarith
              · rw [d] at hsqBC; exact hsqBC
          by_contra hge
          linarith [(sq_le_sq₀ (by linarith) (by norm_num)).mpr (show 8 - xs ≤ 31 / 4 by linarith)]
        · rw [d01] at hsqBC
          have h64 : (8 : ℝ) ^ 2 ≤ r ^ 2 := by
            rw [← hsqBC]; exact (le_max_right _ _).trans (le_max_right _ _)
          linarith [(sq_lt_sq₀ hr.le (show (0 : ℝ) ≤ 8 by norm_num)).mpr hr_lt8]
        · simp only [d12, dist_comm (q4V 2) (q4V 1), dist_self] at hsqBC
          norm_num at hsqBC; linarith
        · simp only [d12, dist_comm (q4V 2) (q4V 1), dist_self] at hsqBC
          norm_num at hsqBC; linarith
        · rw [d12, d23, dist_comm (q4V 3) (q4V 1), d13] at hsqBC; norm_num at hsqBC; linarith
      obtain ⟨kCD, wCD, htkCD, hwCD, hdCD⟩ := hedge_full 2 (by omega)
      change Metric.diam (tri (q4V 2) (q4V 3) wCD) = r at hdCD; rw [dm_tr] at hdCD
      have hsqCD := hmax3_sq _ _ _ dist_nonneg dist_nonneg dist_nonneg hdCD
      have hwCD_0 : wCD = q4V 0 := by
        rcases hwCD with e | e | e | e | e
        · rw [e, d23, dist_comm (q4V 3) S₀, dS0_3] at hsqCD
          have hlt61 : (6 - xs) ^ 2 + 25 < 61 := by
            linarith [sq_lt_sq' (show -(6 : ℝ) < 6 - xs by linarith) (by linarith)]
          have h2lt : dist S₀ (q4V 2) ^ 2 < 61 := by linarith
          linarith [max_lt (show (5 : ℝ) < 61 by norm_num) (max_lt hlt61 h2lt)]
        · exact e
        · rw [e, d23, dist_comm (q4V 3) (q4V 1), d13, d12] at hsqCD
          norm_num at hsqCD; linarith
        · rw [e] at hsqCD; simp only [d23, dist_comm (q4V 3) (q4V 2), dist_self] at hsqCD
          norm_num at hsqCD; linarith
        · rw [e] at hsqCD; simp only [d23, dist_comm (q4V 3) (q4V 2), dist_self] at hsqCD
          norm_num at hsqCD; linarith
      rw [hwCD_0] at htkCD
      change tri (a kCD) (b kCD) (c kCD) = tri (q4V 2) (q4V 3) (q4V 0) at htkCD
      have hnd_k0 : ∀ w, tri (a k0) (b k0) (c k0) = tri (q4V 0) S₀ w →
          cross (q4V 0) S₀ w ≠ 0 := fun _ htw => (tri_eq_mem (hcr k0) htw).1
      rw [dm_tr] at hdk0
      have hsq0 := hmax3_sq _ _ _ dist_nonneg dist_nonneg dist_nonneg hdk0
      rcases hall_vert k0 w0 hw0v with e | e | e | e | e
      · exact hnd_k0 S₀ (e ▸ htk0) (by unfold cross; ring)
      · exact hnd_k0 (q4V 0) (e ▸ htk0) (by unfold cross; ring)
      · exact hnd_k0 (q4V 1) (e ▸ htk0) (by
          rw [hS0_pt]; unfold q4V cross; simp only [px_pt, py_pt]; ring)
      · rw [e, dS0_0, dist_comm (q4V 2) (q4V 0), d02] at hsq0
        have hx2 : xs ^ 2 < 61 :=
          lt_trans ((sq_lt_sq₀ hxs_pos.le (by norm_num)).mpr hxs_quarter) (by norm_num)
        have h2lt : dist S₀ (q4V 2) ^ 2 < 61 := by linarith
        linarith [max_lt hx2 (max_lt h2lt (show (58 : ℝ) < 61 by norm_num))]
      · rw [e] at htk0
        have hk_ne : k0 ≠ kCD := fun ek => by
          have hmem : S₀ ∈ tri (q4V 2) (q4V 3) (q4V 0) := by rw [← htkCD, ← ek, htk0]; exact ct1
          rw [tr_cy, mt_pos (hv 0 2 3 f4_02 f4_23), hS0_pt] at hmem
          have := hmem.2.2; unfold q4V cross at this; simp only [px_pt, py_pt] at this; linarith
        let p := pt 3 (5 / 2 - xs / 20)
        have hp1 : p ∈ interior (tri (q4V 0) S₀ (q4V 3)) := by
          have hc : 0 < cross (q4V 0) S₀ (q4V 3) := by
            rw [hS0_pt]; unfold q4V cross; simp only [px_pt, py_pt]; linarith
          rw [it_pos hc]; change 0 < _ ∧ 0 < _ ∧ 0 < _
          rw [hS0_pt]; unfold q4V cross; simp only [p, px_pt, py_pt]
          have hxs2 : 0 ≤ xs ^ 2 := sq_nonneg xs
          have hxs2' : xs ^ 2 < xs := by rw [sq]; exact mul_lt_of_lt_one_left hxs_pos (by linarith)
          exact ⟨by linarith, by linarith, by linarith⟩
        have hp2 : p ∈ interior (tri (q4V 2) (q4V 3) (q4V 0)) := by
          rw [tr_cy, it_pos (hv 0 2 3 f4_02 f4_23)]
          change 0 < _ ∧ 0 < _ ∧ 0 < _; unfold q4V cross; simp only [p, px_pt, py_pt]
          exact ⟨by linarith, by linarith, by linarith⟩
        have hdj : Disjoint (interior (tri (a k0) (b k0) (c k0)))
            (interior (tri (a kCD) (b kCD) (c kCD))) := hpw' hk_ne
        rw [htk0, htkCD] at hdj; exact Set.disjoint_left.mp hdj hp1 hp2
  obtain ⟨m, _, hm4, hm⟩ := q_le4 hQ
  have hm_eq4 : m = 4 := by by_contra hne; exact hno m (by omega) hm
  subst hm_eq4
  refine ⟨hQ, hno, le_antisymm (Nat.sInf_le hm) (le_csInf ⟨4, hm⟩ fun k hk => ?_)⟩
  by_contra hlt; exact hno k (by omega) hk

/-! ### Module 7: Diameter collapse (`n ≥ 6`) and non-convex simple quadrilateral blow-up -/
private lemma tri_int_cl {a₁ b₁ c₁ a₂ b₂ c₂ z : Plane} (hcr : cross a₂ b₂ c₂ ≠ 0)
    (hdj : Disjoint (interior (tri a₁ b₁ c₁)) (interior (tri a₂ b₂ c₂)))
    (hz1 : z ∈ interior (tri a₁ b₁ c₁)) (hz2 : z ∈ tri a₂ b₂ c₂) : False := by
  obtain ⟨ε0, hε0, hball0⟩ := Metric.isOpen_iff.mp isOpen_interior z hz1
  obtain ⟨o', ho'⟩ := int_tri_ne hcr
  by_cases hoz : o' = z
  · exact Set.disjoint_left.mp hdj hz1 (hoz ▸ ho')
  · have hdo : 0 < dist o' z := dist_pos.mpr hoz
    let δ := min (1 / 2) (ε0 / (2 * dist o' z))
    have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let z' := (1 - δ) • z + δ • o'
    have hz'_1 : z' ∈ interior (tri a₁ b₁ c₁) := hball0 (by
      rw [Metric.mem_ball, dist_eq_norm, show z' - z = δ • (o' - z) by dsimp [z']; module,
        norm_smul, Real.norm_eq_abs, abs_of_pos hδ0, ← dist_eq_norm]
      have hle := (le_div_iff₀ (mul_pos two_pos hdo)).mp
        (min_le_right (1 / 2) (ε0 / (2 * dist o' z)))
      change δ * (2 * dist o' z) ≤ ε0 at hle; linarith)
    have hz'_2 : z' ∈ interior (tri a₂ b₂ c₂) := by
      rw [int_tri_eq hcr] at ho' ⊢
      have hz_ge := (mt_nn hcr z).mp hz2
      have hst : ∀ p q : Plane, 0 ≤ cross p q z / cross a₂ b₂ c₂ →
          0 < cross p q o' / cross a₂ b₂ c₂ → 0 < cross p q z' / cross a₂ b₂ c₂ :=
        fun p q g1 g2 => by
          rw [show cross p q z' / cross a₂ b₂ c₂ = (1 - δ) * (cross p q z / cross a₂ b₂ c₂) +
              δ * (cross p q o' / cross a₂ b₂ c₂) by dsimp [z']; rw [cr_aff]; ring]
          exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.mpr hδ1).le g1) (mul_pos hδ0 g2)
      exact ⟨hst _ _ hz_ge.1 ho'.1, hst _ _ hz_ge.2.1 ho'.2.1, hst _ _ hz_ge.2.2 ho'.2.2⟩
    exact Set.disjoint_left.mp hdj hz'_1 hz'_2
private lemma coll_st {n m : ℕ} (hn3 : 3 ≤ n) {h : ℝ} (hh : 0 < h)
    {x : Fin n → ℝ} (_hx0 : ∀ i, 0 ≤ x i) (_hx1 : ∀ i, x i ≤ 1)
    (hx_rev : ∀ j : ℕ, (hj : j ≤ n - 1) → x ⟨n - 1 - j, by omega⟩ = (j : ℝ) * h)
    (hedge_idx : ∀ j : ℕ, (hj : j + 1 ≤ n - 1) →
      cNx (⟨n - 2 - j, by omega⟩ : Fin n) = ⟨n - 1 - j, by omega⟩)
    {v : Fin n → Plane} (hvd : v = fun i => pt (x i) ((h / 16) * x i * (1 - x i)))
    (hv : iCW v) (a b c : Fin m → Plane) (hcr : ∀ k, cross (a k) (b k) (c k) ≠ 0)
    (hpw' : Pairwise fun k l =>
      Disjoint (interior (tri (a k) (b k) (c k))) (interior (tri (a l) (b l) (c l))))
    (hu' : (⋃ k, tri (a k) (b k) (c k)) = convexHull ℝ (Set.range v))
    {r : ℝ} (hr4 : 4 * h ≤ r) (s : ℕ) (hs : s + 1 + 2 ≤ n - 1)
    {k : Fin m} {u₁ u₂ w : Plane} (htk : tri (a k) (b k) (c k) = tri u₁ u₂ w)
    (hu1 : u₁ = v ⟨n - 3 - s, by omega⟩)
    (hu2s : u₂ ∈ segment ℝ (v ⟨n - 3 - s, by omega⟩) (v ⟨n - 2 - s, by omega⟩))
    (hu2ne : u₂ ≠ u₁) (hxw_lo : ((s + 1 : ℕ) : ℝ) * h + r - h / 16 ≤ px w)
    (k' : Fin m) (p' : Plane) (hp'k : p' ∈ tri (a k') (b k') (c k'))
    (hp'seg : p' ∈ segment ℝ (v ⟨n - 3 - (s + 1), by omega⟩) (v ⟨n - 2 - (s + 1), by omega⟩))
    (hp'x1 : ((s + 1 + 1 : ℕ) : ℝ) * h < px p') (hp'x2 : px p' < ((s + 1 + 2 : ℕ) : ℝ) * h)
    (q : Plane) (hqk' : q ∈ tri (a k') (b k') (c k')) :
    ((s + 1 : ℕ) : ℝ) * h ≤ px q := by
  subst hvd
  let ε : ℝ := h / 16
  have hε : 0 < ε := by positivity
  let v (i : Fin n) : Plane := pt (x i) (ε * x i * (1 - x i))
  let P := convexHull ℝ (Set.range v)
  by_contra hq_lt
  have hqx : px q < ((s + 1 : ℕ) : ℝ) * h := not_le.mp hq_lt
  have hsubk : tri (a k) (b k) (c k) ⊆ P := fun z hz => by
    change z ∈ convexHull ℝ _; rw [← hu']; exact Set.mem_iUnion.mpr ⟨k, hz⟩
  have hsubk' : tri (a k') (b k') (c k') ⊆ P := fun z hz => by
    change z ∈ convexHull ℝ _; rw [← hu']; exact Set.mem_iUnion.mpr ⟨k', hz⟩
  let u := lerp u₁ u₂ (1 / 2)
  have hxr : x ⟨n - 3 - s, by omega⟩ = ((s + 2 : ℕ) : ℝ) * h := by
    have h1 := hx_rev (s + 2) (by omega)
    exact (congrArg x (Fin.ext (show n - 3 - s = n - 1 - (s + 2) by omega))).trans h1
  have hxl : x ⟨n - 2 - s, by omega⟩ = ((s + 1 : ℕ) : ℝ) * h := by
    have h1 := hx_rev (s + 1) (by omega)
    exact (congrArg x (Fin.ext (show n - 2 - s = n - 1 - (s + 1) by omega))).trans h1
  have hu2_x : ((s + 1 : ℕ) : ℝ) * h ≤ px u₂ ∧ px u₂ < ((s + 2 : ℕ) : ℝ) * h := by
    obtain ⟨α, β, hα, hβ, hαβ, heq⟩ := hu2s
    have hβ_pos : 0 < β := lt_of_le_of_ne hβ fun e =>
      hu2ne (by rw [← heq, ← e, show α = 1 by linarith, one_smul, zero_smul, add_zero, hu1])
    have : px u₂ = α * (((s + 2 : ℕ) : ℝ) * h) + β * (((s + 1 : ℕ) : ℝ) * h) := by
      rw [← heq]; simp only [px_add, px_smul, px_pt, hxr, hxl]
    rw [this]
    have hsh : ((s + 2 : ℕ) : ℝ) * h - ((s + 1 : ℕ) : ℝ) * h = h := by push_cast; ring
    have h1 : α * (((s + 2 : ℕ) : ℝ) * h) + β * (((s + 1 : ℕ) : ℝ) * h) =
        ((s + 1 : ℕ) : ℝ) * h + α * h :=
          by linear_combination α * hsh + ((s + 1 : ℕ) : ℝ) * h * hαβ
    have h2 : α * (((s + 2 : ℕ) : ℝ) * h) + β * (((s + 1 : ℕ) : ℝ) * h) =
        ((s + 2 : ℕ) : ℝ) * h - β * h :=
          by linear_combination -β * hsh + ((s + 2 : ℕ) : ℝ) * h * hαβ
    exact ⟨by linarith [mul_nonneg hα hh.le], by linarith [mul_pos hβ_pos hh]⟩
  have hux1 : ((s + 1 : ℕ) : ℝ) * h < px u := by
    simp only [u, px_lp, hu1]; change _ < (1 - 1 / 2) * x _ + 1 / 2 * px u₂
    rw [hxr]; linarith only [hu2_x.1, hh, (by push_cast; ring : ↑(s + 2) * h = ↑(s + 1) * h + h)]
  have hux2 : px u < ((s + 2 : ℕ) : ℝ) * h := by
    simp only [u, px_lp, hu1]; change (1 - 1 / 2) * x _ + 1 / 2 * px u₂ < _
    rw [hxr]; linarith [hu2_x.2]
  have hxw_gt : ((s + 3 : ℕ) : ℝ) * h < px w := by
    linarith only [hxw_lo, hr4, hh, (by push_cast; ring : ↑(s + 3) * h = ↑(s + 1) * h + 2 * h)]
  have hp'x1' : ((s + 2 : ℕ) : ℝ) * h < px p' := (show s + 1 + 1 = s + 2 by omega) ▸ hp'x1
  have hp'x2' : px p' < ((s + 3 : ℕ) : ℝ) * h := (show s + 1 + 2 = s + 3 by omega) ▸ hp'x2
  have hupper : ∀ (j : ℕ) (hj : j + 1 ≤ n - 1) (e z : Plane),
      e ∈ segment ℝ (v ⟨n - 2 - j, by omega⟩) (v ⟨n - 1 - j, by omega⟩) →
      z ∈ P → px z = px e → py z ≤ py e := by
    intro j hj e z hes hzP hxz
    let ij : Fin n := ⟨n - 2 - j, by omega⟩
    have hnxt := hedge_idx j hj; have hge := (cw_mm hn3 hv z).mp hzP ij
    have h0 : cross (v ij) (v (cNx ij)) e = 0 := by
      have heP : e ∈ P := (convex_convexHull ℝ (Set.range v)).segment_subset
        (subset_convexHull ℝ (Set.range v) ⟨ij, rfl⟩)
        (subset_convexHull ℝ (Set.range v) ⟨⟨n - 1 - j, by omega⟩, rfl⟩) hes
      exact (ccw_ee hn3 hv ij heP).mpr (by rwa [hnxt])
    have hdiff : cross (v ij) (v (cNx ij)) z -
        cross (v ij) (v (cNx ij)) e = -h * (py z - py e) := by
      have e1 : px (v ij) = ((j + 1 : ℕ) : ℝ) * h := by
        have h1 := hx_rev (j + 1) hj
        exact (congrArg x (Fin.ext (show n - 2 - j = n - 1 - (j + 1) by omega))).trans h1
      have e2 : px (v (cNx ij)) = (j : ℝ) * h := by
        rw [hnxt]; exact hx_rev j (by omega)
      unfold cross; rw [e1, e2, hxz]; push_cast; ring
    change 0 ≤ cross (v ij) (v (cNx ij)) z at hge
    have h0' : 0 ≤ -h * (py z - py e) := by linarith
    by_contra hgt
    linarith [mul_pos hh (show 0 < py z - py e by linarith)]
  have hdqp : 0 < px p' - px q := sub_pos.mpr (hqx.trans (hux1.trans (hux2.trans hp'x1')))
  have hduw : 0 < px w - px u := sub_pos.mpr (hux2.trans (hp'x1'.trans (hp'x2'.trans hxw_gt)))
  let y_qp (X : ℝ) : ℝ := py q + ((X - px q) / (px p' - px q)) * (py p' - py q)
  let y_uw (X : ℝ) : ℝ := py u + ((X - px u) / (px w - px u)) * (py w - py u)
  have hqp_le_u : y_qp (px u) ≤ py u := by
    let t := (px u - px q) / (px p' - px q)
    have ht0 : 0 < t := div_pos (sub_pos.mpr (hqx.trans hux1)) hdqp
    have ht1 : t < 1 := (div_lt_one hdqp).mpr (sub_lt_sub_right (hux2.trans hp'x1') _)
    have hzP : lerp q p' t ∈ P := (convex_convexHull ℝ _) (hsubk' hqk') (hsubk' hp'k)
      (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hxz : px (lerp q p' t) = px u := by
      rw [px_lp]; linear_combination div_mul_cancel₀ (px u - px q) hdqp.ne'
    have hu_seg : u ∈ segment ℝ (v ⟨n - 2 - (s + 1), by omega⟩)
        (v ⟨n - 1 - (s + 1), by omega⟩) := by
      have hu1_s : u₁ ∈ segment ℝ (v ⟨n - 3 - s, by omega⟩) (v ⟨n - 2 - s, by omega⟩) := by
        rw [hu1]; exact left_mem_segment ℝ _ _
      have hm : u ∈ segment ℝ (v ⟨n - 3 - s, by omega⟩) (v ⟨n - 2 - s, by omega⟩) :=
        (convex_segment _ _) hu1_s hu2s (by norm_num) (by norm_num) (by ring)
      convert hm using 3 <;> exact Fin.ext (by dsimp; omega)
    have hle := hupper (s + 1) (by omega) u (lerp q p' t) hu_seg hzP hxz
    have hyz : py (lerp q p' t) = y_qp (px u) := by rw [py_lp]; dsimp [y_qp, t]; ring
    rwa [← hyz]
  have huw_le_p' : y_uw (px p') ≤ py p' := by
    let t := (px p' - px u) / (px w - px u)
    have ht0 : 0 < t := div_pos (sub_pos.mpr (hux2.trans hp'x1')) hduw
    have ht1 : t < 1 := (div_lt_one hduw).mpr (sub_lt_sub_right (hp'x2'.trans hxw_gt) _)
    have huP : u ∈ P := hsubk (htk.symm ▸ (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      (by norm_num) (by norm_num) (by ring))
    have hwP : w ∈ P := hsubk (htk.symm ▸ ct2)
    have hzP : lerp u w t ∈ P := (convex_convexHull ℝ _) huP hwP
      (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hxz : px (lerp u w t) = px p' := by
      rw [px_lp]; linear_combination div_mul_cancel₀ (px p' - px u) hduw.ne'
    have hp'_seg' : p' ∈ segment ℝ (v ⟨n - 2 - (s + 2), by omega⟩)
        (v ⟨n - 1 - (s + 2), by omega⟩) := by
      convert hp'seg using 3 <;> exact Fin.ext (by dsimp; omega)
    have hle := hupper (s + 2) (by omega) p' (lerp u w t) hp'_seg' hzP hxz
    have hyz : py (lerp u w t) = y_uw (px p') := by rw [py_lp]; dsimp [y_uw, t]; ring
    rwa [← hyz]
  have hqp_lt_u : y_qp (px u) < py u := lt_of_le_of_ne hqp_le_u fun heq => by
    let t := (px u - px q) / (px p' - px q); have ht0 : 0 < t := div_pos (by linarith) hdqp
    have ht1 : t < 1 := (div_lt_one hdqp).mpr (by linarith)
    let is1 : Fin n := ⟨n - 3 - s, by omega⟩
    have hnxt : cNx is1 = ⟨n - 2 - s, by omega⟩ := by
      simpa [is1, show n - 2 - (s + 1) = n - 3 - s by omega,
        show n - 1 - (s + 1) = n - 2 - s by omega] using hedge_idx (s + 1) (by omega)
    have hzu : lerp q p' t = u := pt_ext
      (by rw [px_lp]; linear_combination div_mul_cancel₀ (px u - px q) hdqp.ne')
      (by rw [py_lp]; rw [← heq]; dsimp [y_qp, t]; ring)
    have hu0 : cross (v is1) (v (cNx is1)) u = 0 :=
      (ccw_ee hn3 hv is1 (hsubk (htk.symm ▸ (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (by norm_num) (by norm_num) (by ring)))).mpr
        (by rw [hnxt]; refine (convex_segment _ _) ?_ hu2s (by norm_num) (by norm_num) (by ring)
            rw [hu1]; exact left_mem_segment ℝ _ _)
    have haff := cr_aff (v is1) (v (cNx is1)) q p' t
    change cross _ _ (lerp q p' t) = _ at haff; rw [hzu, hu0] at haff
    have gq := (cw_mm hn3 hv q).mp (hsubk' hqk') is1
    have gp := (cw_mm hn3 hv p').mp (hsubk' hp'k) is1
    have hq0 : cross (v is1) (v (cNx is1)) q = 0 := by
      have hq' : (1 - t) * cross (v is1) (v (cNx is1)) q = 0 := by
        linarith [mul_nonneg (sub_pos.mpr ht1).le gq, mul_nonneg ht0.le gp]
      exact (mul_eq_zero.mp hq').resolve_left (sub_pos.mpr ht1).ne'
    obtain ⟨α, β, hα, hβ, hαβ, hqe⟩ := (ccw_ee hn3 hv is1 (hsubk' hqk')).mp hq0
    rw [hnxt] at hqe
    have : ((s + 1 : ℕ) : ℝ) * h ≤ px q := by
      rw [← hqe]; simp only [px_add, px_smul, px_pt]
      change _ ≤ α * x ⟨n - 3 - s, _⟩ + β * x ⟨n - 2 - s, _⟩; rw [hxr, hxl]
      have hsh : ((s + 2 : ℕ) : ℝ) * h = ((s + 1 : ℕ) : ℝ) * h + h := by push_cast; ring
      have h1 : α * (((s + 1 : ℕ) : ℝ) * h + h) + β * (((s + 1 : ℕ) : ℝ) * h) =
          (α + β) * (((s + 1 : ℕ) : ℝ) * h) + α * h := by ring
      rw [hsh, h1, hαβ, one_mul]; linarith [mul_nonneg hα hh.le]
    linarith
  have hgu : y_qp (px u) - y_uw (px u) < 0 := by
    dsimp only [y_uw]; rw [sub_self, zero_div, zero_mul, add_zero]; exact sub_neg.mpr hqp_lt_u
  have hgp : 0 ≤ y_qp (px p') - y_uw (px p') := by
    dsimp [y_qp]; rw [div_self hdqp.ne', one_mul, add_sub_cancel]; exact sub_nonneg.mpr huw_le_p'
  let g0 := y_qp (px u) - y_uw (px u); let g1 := y_qp (px p') - y_uw (px p')
  let lam := (-g0) / (g1 - g0); have hgd : 0 < g1 - g0 := sub_pos.mpr (lt_of_lt_of_le hgu hgp)
  have hlam0 : 0 < lam := div_pos (neg_pos.mpr hgu) hgd
  have hlam1 : lam ≤ 1 := (div_le_one hgd).mpr (by linarith only [hgp])
  let Xs := (1 - lam) * px u + lam * px p'
  have hXs_u : px u < Xs := by
    dsimp [Xs]; linarith [mul_pos hlam0 (show 0 < px p' - px u by linarith)]
  have hXs_p : Xs ≤ px p' := by
    dsimp [Xs]; linarith [mul_nonneg (sub_nonneg.mpr hlam1) (show 0 ≤ px p' - px u by linarith)]
  have hy_eq : y_qp Xs = y_uw Xs := by
    have hlin_g : y_qp Xs - y_uw Xs = (1 - lam) * g0 + lam * g1 := by
      dsimp only [Xs, g0, g1, y_qp, y_uw]; ring
    have h0 : (1 - lam) * g0 + lam * g1 = 0 := by
      have hne : g1 - g0 ≠ 0 := sub_ne_zero.mpr (lt_of_lt_of_le hgu hgp).ne'
      linear_combination div_mul_cancel₀ (-g0) hne
    linarith
  let zs := pt Xs (y_uw Xs)
  have hzs_int : zs ∈ interior (tri (a k) (b k) (c k)) := by
    let tu := (Xs - px u) / (px w - px u); have htu0 : 0 < tu := div_pos (by linarith) hduw
    have htu1 : tu < 1 := (div_lt_one hduw).mpr (by linarith)
    have hzs_bary : zs = ((1 - tu) / 2) • u₁ + ((1 - tu) / 2) • u₂ + tu • w := by
      have h1 : zs = lerp u w tu := pt_ext
        (by simp only [zs, lerp, px_pt, px_add, px_smul]
            linear_combination -div_mul_cancel₀ (Xs - px u) hduw.ne')
        (by simp only [zs, lerp, py_pt, py_add, py_smul, y_uw, tu]; ring)
      rw [h1]; exact pt_ext (by simp only [u, lerp, px_add, px_smul]; ring)
        (by simp only [u, lerp, py_add, py_smul]; ring)
    have hws : (1 - tu) / 2 + (1 - tu) / 2 + tu = 1 := by ring
    have hcr_u : cross u₁ u₂ w ≠ 0 := (tri_eq_mem (hcr k) htk).1
    rw [htk, int_tri_eq hcr_u]; change 0 < _ ∧ 0 < _ ∧ 0 < _; rw [hzs_bary]
    have c0 : cross u₂ w (((1 - tu) / 2) • u₁ + ((1 - tu) / 2) • u₂ + tu • w) =
        ((1 - tu) / 2) * cross u₁ u₂ w := by
      rw [cr_br _ _ _ _ _ _ _ _ hws]; unfold cross; ring
    have c1 : cross w u₁ (((1 - tu) / 2) • u₁ + ((1 - tu) / 2) • u₂ + tu • w) =
        ((1 - tu) / 2) * cross u₁ u₂ w := by
      rw [cr_br _ _ _ _ _ _ _ _ hws]; unfold cross; ring
    have c2 : cross u₁ u₂ (((1 - tu) / 2) • u₁ + ((1 - tu) / 2) • u₂ + tu • w) =
        tu * cross u₁ u₂ w := by
      rw [cr_br _ _ _ _ _ _ _ _ hws]; unfold cross; ring
    rw [c0, c1, c2, mul_div_cancel_right₀ _ hcr_u, mul_div_cancel_right₀ _ hcr_u]
    exact ⟨half_pos (sub_pos.mpr htu1), half_pos (sub_pos.mpr htu1), htu0⟩
  have hzs_k' : zs ∈ tri (a k') (b k') (c k') := by
    let tq := (Xs - px q) / (px p' - px q)
    have htq0 : 0 ≤ tq := div_nonneg (sub_nonneg.mpr (hqx.trans (hux1.trans hXs_u)).le) hdqp.le
    have htq1 : tq ≤ 1 := (div_le_one hdqp).mpr (sub_le_sub_right hXs_p _)
    have : zs = lerp q p' tq := pt_ext
      (by simp only [zs, lerp, px_pt, px_add, px_smul]
          linear_combination -div_mul_cancel₀ (Xs - px q) hdqp.ne')
      (by simp only [zs, lerp, py_pt, py_add, py_smul, ← hy_eq, y_qp, tq]; ring)
    exact this.symm ▸ (convex_convexHull ℝ _) hqk' hp'k (sub_nonneg.mpr htq1) htq0 (by ring)
  have hkk' : k ≠ k' := fun e => by
    subst e
    obtain ⟨f0, f1, f2, hf0, hf1, hf2, hfs, hqe⟩ := (mem_tri _ _ _ q).mp (htk ▸ hqk')
    have hx1' : px u₁ = ((s + 2 : ℕ) : ℝ) * h := by rw [hu1]; exact hxr
    have : ((s + 1 : ℕ) : ℝ) * h ≤ px q := by
      rw [hqe]; simp only [px_add, px_smul]
      have g1 : ((s + 1 : ℕ) : ℝ) * h ≤ px u₁ := by linarith only [hux1, hux2, hx1']
      have g3 : ((s + 1 : ℕ) : ℝ) * h ≤ px w := by linarith only [hux1, hduw]
      calc ((s + 1 : ℕ) : ℝ) * h = (f0 + f1 + f2) * (((s + 1 : ℕ) : ℝ) * h) := by rw [hfs, one_mul]
        _ ≤ f0 * px u₁ + f1 * px u₂ + f2 * px w := by
              rw [add_mul, add_mul]
              exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left g1 hf0)
                (mul_le_mul_of_nonneg_left hu2_x.1 hf1)) (mul_le_mul_of_nonneg_left g3 hf2)
    linarith
  exact tri_int_cl (hcr k') (hpw' hkk') hzs_int hzs_k'
private lemma ngon_coll {n : ℕ} (hn : 6 ≤ n) :
    ∃ P : Set Plane, IsConvexNGon n P ∧
      ∀ m r, HasEquidiameterTriangulationOfDiam P m r →
        r < (4 / ((n - 1 : ℕ) : ℝ)) * Metric.diam P := by
  have hn3 : 3 ≤ n := by omega
  have hn1_ge : (5 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 5 ≤ n - 1 by omega)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by linarith
  let h : ℝ := 1 / ((n - 1 : ℕ) : ℝ); let ε : ℝ := h / 16
  have hh : 0 < h := one_div_pos.mpr hn1_pos
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hh_hi : h ≤ 1 / 5 := by dsimp [h]; gcongr
  have hnh : ((n - 1 : ℕ) : ℝ) * h = 1 := mul_one_div_cancel hn1_pos.ne'
  let x (i : Fin n) : ℝ := 1 - (i.1 : ℝ) * h
  have hx_anti : StrictAnti x := fun i j hij => by
    dsimp [x]; have : (i.1 : ℝ) < (j.1 : ℝ) := by exact_mod_cast hij
    nlinarith
  have hx0_val : x ⟨0, by omega⟩ = 1 := by simp [x]
  have hxl_val : x ⟨n - 1, by omega⟩ = 0 := by dsimp [x]; rw [hnh, sub_self]
  have hx0 : ∀ i : Fin n, 0 ≤ x i := fun i => by
    have hi_le : i ≤ ⟨n - 1, by omega⟩ := Fin.le_def.mpr (Nat.le_pred_of_lt i.2)
    simpa only [hxl_val] using hx_anti.antitone hi_le
  have hx1 : ∀ i : Fin n, x i ≤ 1 := fun i => by
    simpa only [hx0_val] using hx_anti.antitone (show (⟨0,
      by omega⟩ : Fin n) ≤ i from Fin.le_def.mpr (Nat.zero_le _))
  let v (i : Fin n) : Plane := pt (x i) (ε * x i * (1 - x i))
  have hv : iCW v := ccw_parab hε hx_anti; let P := convexHull ℝ (Set.range v)
  have hP : IsConvexNGon n P := ng_c hn3 hv
  have hdiamP : Metric.diam P = 1 := by
    let V : Finset Plane := Finset.univ.image v
    have hPeq : P = convexHull ℝ (V : Set Plane) := by simp [P, V]
    have hd0l : dist (v ⟨0, by omega⟩) (v ⟨n - 1, by omega⟩) = 1 :=
      (sq_eq_sq₀ dist_nonneg zero_le_one).mp (by
        rw [dsq_eq]; simp [v, hx0_val, hxl_val, px_pt, py_pt])
    refine le_antisymm ?_ (by
      rw [← hd0l, hPeq]
      exact Metric.dist_le_diam_of_mem (bd_hl V)
        (subset_convexHull ℝ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        (subset_convexHull ℝ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    obtain ⟨p, hp, q, hq, hd⟩ := dm_h (V := V)
      ⟨v ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    rw [hPeq, hd]
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    have hsq : dist (v i) (v j) ^ 2 ≤ 1 := by
      rw [dsq_eq]; simp only [v, px_pt, py_pt]
      have hid : (x i - x j) ^ 2 + (ε * x i * (1 - x i) - ε * x j * (1 - x j)) ^ 2 =
          (x i - x j) ^ 2 * (1 + ε ^ 2 * (1 - x i - x j) ^ 2) := by ring
      rw [hid]
      by_cases hfull : |x i - x j| ≤ 1 - h
      · have hdx2 : (x i - x j) ^ 2 ≤ (1 - h) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (x i - x j)]) hfull
        have h1x : (1 - x i - x j) ^ 2 ≤ 1 := by
          have := sq_le_sq' (show -(1 : ℝ) ≤ 1 - x i - x j by linarith [hx1 i, hx1 j])
            (show 1 - x i - x j ≤ 1 by linarith [hx0 i, hx0 j]); linarith
        have hf2 : 1 + ε ^ 2 * (1 - x i - x j) ^ 2 ≤ 1 + ε ^ 2 :=
          add_le_add_right (mul_le_of_le_one_right (sq_nonneg ε) h1x) 1
        calc (x i - x j) ^ 2 * (1 + ε ^ 2 * (1 - x i - x j) ^ 2)
            ≤ (1 - h) ^ 2 * (1 + ε ^ 2) := mul_le_mul hdx2 hf2 (by positivity) (by positivity)
          _ ≤ 1 := by
              have hε2 : ε ^ 2 = h ^ 2 / 256 := by dsimp [ε]; ring
              rw [hε2]
              have h2 : h ^ 2 ≤ h := by rw [sq]; exact mul_le_of_le_one_right hh.le (by linarith)
              have h3 : 0 ≤ h ^ 3 := pow_nonneg hh.le 3
              have h4 : h ^ 4 ≤ h ^ 3 := by
                rw [show h ^ 4 = h ^ 3 * h by ring]; exact mul_le_of_le_one_right h3 (by linarith)
              linarith only [hh, h2, h3, h4]
      · have hgt : 1 - h < |x i - x j| := not_le.mp hfull
        have hends : (i.1 = 0 ∧ j.1 = n - 1) ∨ (i.1 = n - 1 ∧ j.1 = 0) := by
          by_contra hne
          have hdiff : |(i.1 : ℝ) - (j.1 : ℝ)| ≤ ((n - 2 : ℕ) : ℝ) := by
            have : (i.1 ≤ j.1 ∧ j.1 - i.1 ≤ n - 2) ∨ (j.1 ≤ i.1 ∧ i.1 - j.1 ≤ n - 2) := by omega
            rcases this with ⟨g1, g2⟩ | ⟨g1, g2⟩
            · have g1r : (i.1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast g1
              have g2r : (j.1 : ℝ) - (i.1 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by
                rw [← Nat.cast_sub g1]; exact_mod_cast g2
              rw [abs_of_nonpos (by linarith)]; linarith
            · have g1r : (j.1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast g1
              have g2r : (i.1 : ℝ) - (j.1 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by
                rw [← Nat.cast_sub g1]; exact_mod_cast g2
              rw [abs_of_nonneg (by linarith)]; linarith
          have h1 : |x i - x j| = |(i.1 : ℝ) - (j.1 : ℝ)| * h := by
            dsimp [x]; rw [show 1 - (i.1 : ℝ) * h - (1 - (j.1 : ℝ) * h) =
              -((i.1 : ℝ) - (j.1 : ℝ)) * h by ring, abs_mul, abs_neg, abs_of_pos hh]
          have h2 : ((n - 2 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) - 1 := by
            rw [show n - 1 = (n - 2) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring
          have h3 : ((n - 2 : ℕ) : ℝ) * h = 1 - h := by
            rw [h2, sub_mul, one_mul]; dsimp [h]; rw [mul_one_div_cancel hn1_pos.ne']
          linarith [mul_le_mul_of_nonneg_right hdiff hh.le]
        rcases hends with ⟨ei, ej⟩ | ⟨ei, ej⟩
        · rw [show i = ⟨0, by omega⟩ from Fin.ext ei,
            show j = ⟨n - 1, by omega⟩ from Fin.ext ej, hx0_val, hxl_val]; norm_num
        · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext ei,
            show j = ⟨0, by omega⟩ from Fin.ext ej, hx0_val, hxl_val]; norm_num
    exact (sq_le_sq₀ dist_nonneg zero_le_one).mp (by simpa using hsq)
  refine ⟨P, hP, fun m r ⟨hr, T, hnd, hpw, hunion, hdiam⟩ => ?_⟩
  rw [hdiamP, mul_one, show 4 / ((n - 1 : ℕ) : ℝ) = 4 * h by dsimp [h]; ring]
  by_contra hge
  have hr4 : 4 * h ≤ r := not_lt.mp hge
  choose a b c hnc hTeq using hnd
  have hcr : ∀ k, cross (a k) (b k) (c k) ≠ 0 := fun k => (nt_c _ _ _).mp (hnc k)
  have hpw' : Pairwise (fun k l =>
      Disjoint (interior (tri (a k) (b k) (c k))) (interior (tri (a l) (b l) (c l)))) :=
    fun k l hne => by
      have h0 : Disjoint (interior (T k)) (interior (T l)) := hpw hne
      rwa [hTeq k, hTeq l] at h0
  have hu' : (⋃ k, tri (a k) (b k) (c k)) = P := by
    rw [← hunion]; exact Set.iUnion_congr fun k => (hTeq k).symm
  have hx_rev : ∀ j : ℕ, (hj : j ≤ n - 1) → x ⟨n - 1 - j, by omega⟩ = (j : ℝ) * h :=
    fun j hj => by
      dsimp [x]; rw [Nat.cast_sub hj, sub_mul, hnh]; ring
  have hedge_idx : ∀ j : ℕ, (hj : j + 1 ≤ n - 1) →
      cNx (⟨n - 2 - j, by omega⟩ : Fin n) = ⟨n - 1 - j, by omega⟩ :=
    fun j hj => Fin.ext (by
      dsimp [cNx]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
  let EdgeBound (s : ℕ) : Prop :=
    ∀ (hs : s + 2 ≤ n - 1) (k : Fin m) (p' : Plane),
      p' ∈ tri (a k) (b k) (c k) →
      p' ∈ segment ℝ (v ⟨n - 3 - s, by omega⟩) (v ⟨n - 2 - s, by omega⟩) →
      ((s + 1 : ℕ) : ℝ) * h < px p' → px p' < ((s + 2 : ℕ) : ℝ) * h →
      ∀ q ∈ tri (a k) (b k) (c k), (s : ℝ) * h ≤ px q
  have hextract : ∀ s : ℕ, (hs : s + 2 ≤ n - 1) → EdgeBound s →
      ∃ (k : Fin m) (u₁ u₂ w : Plane),
        tri (a k) (b k) (c k) = tri u₁ u₂ w ∧
        u₁ = v ⟨n - 3 - s, by omega⟩ ∧
        u₂ ∈ segment ℝ (v ⟨n - 3 - s, by omega⟩) (v ⟨n - 2 - s, by omega⟩) ∧
        u₂ ≠ u₁ ∧ ((s + 1 : ℕ) : ℝ) * h + r - ε ≤ px w := by
    intro s hs hEB
    let is1 : Fin n := ⟨n - 3 - s, by omega⟩
    have hnxt : cNx is1 = ⟨n - 2 - s, by omega⟩ := by
      simpa [is1, show n - 2 - (s + 1) = n - 3 - s by omega,
        show n - 1 - (s + 1) = n - 2 - s by omega] using hedge_idx (s + 1) (by omega)
    obtain ⟨k, u₁, u₂, w, htk, _, hu1, hu2s, hu2ne⟩ := ex_etri hn3 hv a b c hcr hu' is1
    rw [hnxt] at hu2s
    have hxr : x is1 = ((s + 2 : ℕ) : ℝ) * h := by
      have h1 := hx_rev (s + 2) hs
      exact (congrArg x (Fin.ext (show n - 3 - s = n - 1 - (s + 2) by omega))).trans h1
    have hxl : x ⟨n - 2 - s, by omega⟩ = ((s + 1 : ℕ) : ℝ) * h := by
      have h1 := hx_rev (s + 1) (by omega)
      exact (congrArg x (Fin.ext (show n - 2 - s = n - 1 - (s + 1) by omega))).trans h1
    have hu2_x : ((s + 1 : ℕ) : ℝ) * h ≤ px u₂ ∧ px u₂ < ((s + 2 : ℕ) : ℝ) * h := by
      obtain ⟨α, β, hα, hβ, hαβ, heq⟩ := hu2s
      have hβ_pos : 0 < β := lt_of_le_of_ne hβ fun e =>
        hu2ne (by rw [← heq, ← e, show α = 1 by linarith, one_smul, zero_smul, add_zero])
      have hpx : px u₂ = α * (((s + 2 : ℕ) : ℝ) * h) + β * (((s + 1 : ℕ) : ℝ) * h) := by
        rw [← heq]; simp [v, px_add, px_smul, px_pt, hxr, hxl]
      rw [hpx]
      have hsh : ((s + 2 : ℕ) : ℝ) * h - ((s + 1 : ℕ) : ℝ) * h = h := by push_cast; ring
      have h1 : α * (((s + 2 : ℕ) : ℝ) * h) + β * (((s + 1 : ℕ) : ℝ) * h) =
          ((s + 1 : ℕ) : ℝ) * h + α * h :=
            by linear_combination α * hsh + ((s + 1 : ℕ) : ℝ) * h * hαβ
      have h2 : α * (((s + 2 : ℕ) : ℝ) * h) + β * (((s + 1 : ℕ) : ℝ) * h) =
          ((s + 2 : ℕ) : ℝ) * h - β * h :=
            by linear_combination -β * hsh + ((s + 2 : ℕ) : ℝ) * h * hαβ
      exact ⟨by linarith [mul_nonneg hα hh.le], by linarith [mul_pos hβ_pos hh]⟩
    let um := lerp u₁ u₂ (1 / 2)
    have hum_tk : um ∈ tri (a k) (b k) (c k) := by
      rw [htk]; exact (convex_convexHull ℝ _) ct0 ct1 (by norm_num) (by norm_num) (by ring)
    have hum_seg : um ∈ segment ℝ (v is1) (v ⟨n - 2 - s, by omega⟩) :=
      (convex_segment _ _) (hu1 ▸ left_mem_segment ℝ _ _) hu2s
        (by norm_num) (by norm_num) (by ring)
    have hum_x1 : ((s + 1 : ℕ) : ℝ) * h < px um := by
      simp only [um, px_lp, hu1]; change _ < (1 - 1 / 2) * x is1 + 1 / 2 * px u₂
      rw [hxr]; push_cast at *; linarith [hu2_x.1]
    have hum_x2 : px um < ((s + 2 : ℕ) : ℝ) * h := by
      simp only [um, px_lp, hu1]; change (1 - 1 / 2) * x is1 + 1 / 2 * px u₂ < _
      rw [hxr]; linarith [hu2_x.2]
    have hw_tk : w ∈ tri (a k) (b k) (c k) := htk.symm ▸ ct2
    have hw_ge_s : (s : ℝ) * h ≤ px w := hEB hs k um hum_tk hum_seg hum_x1 hum_x2 w hw_tk
    have hsubT : tri (a k) (b k) (c k) ⊆ P := fun z hz => hu' ▸ Set.mem_iUnion.mpr ⟨k, hz⟩
    have hu1_tk : u₁ ∈ tri (a k) (b k) (c k) := by rw [htk]; exact ct0
    have hu2_tk : u₂ ∈ tri (a k) (b k) (c k) := by rw [htk]; exact ct1
    have hwb := par_bds hε hx0 hx1 (hsubT hw_tk)
    have hu1b := par_bds hε hx0 hx1 (hsubT hu1_tk)
    have hu2b := par_bds hε hx0 hx1 (hsubT hu2_tk)
    have hdk : Metric.diam (tri u₁ u₂ w) = r := by
      rw [← htk]; change Metric.diam (convexHull ℝ _) = r; rw [← hTeq k]; exact hdiam k
    rw [dm_tr] at hdk
    have hpx_u1 : px u₁ = ((s + 2 : ℕ) : ℝ) * h := by rw [hu1]; exact hxr
    have hd12 : dist u₁ u₂ < r := by
      have d1 := d_le_add u₁ u₂
      have dx : |px u₁ - px u₂| ≤ h := by
        rw [abs_of_nonneg (by linarith [hu2_x.2]), hpx_u1]; push_cast at *; linarith [hu2_x.1]
      have dy : |py u₁ - py u₂| ≤ ε :=
        abs_le.mpr ⟨by linarith [hu1b.2.2.1, hu2b.2.2.2], by linarith [hu2b.2.2.1, hu1b.2.2.2]⟩
      dsimp [ε] at dy; linarith
    have hxw_gt : ((s + 2 : ℕ) : ℝ) * h < px w := by
      by_contra hle
      have hle' : px w ≤ ((s + 2 : ℕ) : ℝ) * h := not_lt.mp hle
      have hsm : ∀ z : Plane, ((s + 1 : ℕ) : ℝ) * h ≤ px z → px z ≤ ((s + 2 : ℕ) : ℝ) * h →
          0 ≤ py z → py z ≤ ε → dist z w < r := fun z z1 z2 y1 y2 => by
        have d1 := d_le_add z w
        have dx : |px z - px w| ≤ 2 * h := by
          push_cast at *; exact abs_le.mpr ⟨by linarith, by linarith⟩
        have dy : |py z - py w| ≤ ε :=
          abs_le.mpr ⟨by linarith [hwb.2.2.2], by linarith [hwb.2.2.1]⟩
        dsimp [ε] at dy; linarith
      have s1 := hsm u₂ hu2_x.1 hu2_x.2.le hu2b.2.2.1 hu2b.2.2.2
      have s2 := hsm u₁ (by rw [hpx_u1]; push_cast; linarith) hpx_u1.le hu1b.2.2.1 hu1b.2.2.2
      rw [dist_comm] at s2; linarith [max_lt hd12 (max_lt s1 s2)]
    have hup : ∀ z : Plane, ((s + 1 : ℕ) : ℝ) * h ≤ px z → px z ≤ px w →
        0 ≤ py z → py z ≤ ε → dist z w ≤ (px w - ((s + 1 : ℕ) : ℝ) * h) + ε :=
      fun z z1 z2 y1 y2 => by
        have d1 := d_le_add z w; rw [abs_sub_comm, abs_of_nonneg (by linarith)] at d1
        have dy : |py z - py w| ≤ ε :=
          abs_le.mpr ⟨by linarith [hwb.2.2.2], by linarith [hwb.2.2.1]⟩
        linarith
    have u1w := hup u₁ (by rw [hpx_u1]; push_cast; linarith) (by linarith) hu1b.2.2.1 hu1b.2.2.2
    have u2w := hup u₂ hu2_x.1 (by linarith [hu2_x.2]) hu2b.2.2.1 hu2b.2.2.2; rw [dist_comm] at u1w
    have : r ≤ (px w - ((s + 1 : ℕ) : ℝ) * h) + ε := by
      rcases max_choice (dist u₁ u₂) (max (dist u₂ w) (dist w u₁)) with c | c
      · rw [c] at hdk; linarith
      · rw [← hdk, c]; exact max_le u2w u1w
    exact ⟨k, u₁, u₂, w, htk, hu1, hu2s, fun e => hu2ne (e.trans hu1),
      by dsimp only [ε] at *; linarith⟩
  have hall_EB : ∀ s : ℕ, EdgeBound s := by
    intro s; induction s with
    | zero =>
      intro _ k _ _ _ _ _ q hq
      have hqP : q ∈ P := by rw [← hu']; exact Set.mem_iUnion.mpr ⟨k, hq⟩
      simpa using (par_bds hε hx0 hx1 hqP).1
    | succ s ih =>
      intro hs k' p' hp'k hp'seg hp'x1 hp'x2 q hqk'
      obtain ⟨k, u₁, u₂, w, htk, hu1, hu2s, hu2ne, hxw_lo⟩ := hextract s (by omega) ih
      exact coll_st hn3 hh hx0 hx1 hx_rev hedge_idx rfl hv a b c hcr hpw' hu' hr4 s hs
        htk hu1 hu2s hu2ne hxw_lo k' p' hp'k hp'seg hp'x1 hp'x2 q hqk'
  obtain ⟨k, _, _, w, htk, _, _, _, hxw_lo⟩ := hextract (n - 4) (by omega) (hall_EB (n - 4))
  have hwP : w ∈ P := by rw [← hu']; exact Set.mem_iUnion.mpr ⟨k, htk.symm ▸ ct2⟩
  have hxw1 : px w ≤ 1 := (par_bds hε hx0 hx1 hwP).2.1
  have hs1 : ((n - 4 + 1 : ℕ) : ℝ) * h = 1 - 2 * h := by
    have he : ((n - 1 : ℕ) : ℝ) = ((n - 4 + 1 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (show n - 1 = (n - 4 + 1) + 2 by omega)
    have : ((n - 4 + 1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) - 2 := eq_sub_of_add_eq he.symm
    rw [this, sub_mul, hnh]
  rw [hs1] at hxw_lo; dsimp [ε] at hxw_lo; linarith
private lemma ncvx_unb :
    (∀ Q : Set Plane, IsNonconvexSimpleQuadrilateral Q →
      ∃ m : ℕ, 1 ≤ m ∧ HasEquidiameterTriangulation Q m) ∧
    (∀ M : ℕ, ∃ Q : Set Plane, IsNonconvexSimpleQuadrilateral Q ∧
      M ≤ minEquidiameterTriangles Q) := by
  have hex : ∀ Q : Set Plane, IsNonconvexSimpleQuadrilateral Q →
      ∃ m : ℕ, 1 ≤ m ∧ HasEquidiameterTriangulation Q m := by
    rintro Q ⟨a, b, c, d, hnc1, hnc2, hdisj, _, rfl⟩
    have hc1 := (nt_c a b c).mp hnc1; have hc2 := (nt_c a c d).mp hnc2
    let r := min (Metric.diam (tri a b c)) (Metric.diam (tri a c d))
    have hd1 : 0 < Metric.diam (tri a b c) := lt_of_lt_of_le
      (dist_pos.mpr (show a ≠ b from fun e => hc1 (by rw [e]; unfold cross; ring)))
      (by rw [dm_tr]; exact le_max_left _ _)
    have hd2 : 0 < Metric.diam (tri a c d) := lt_of_lt_of_le
      (dist_pos.mpr (show a ≠ c from fun e => hc2 (by rw [e]; unfold cross; ring)))
      (by rw [dm_tr]; exact le_max_left _ _)
    have hr : 0 < r := lt_min hd1 hd2
    obtain ⟨L1, h1, _, hL1⟩ := ct_any hc1 hr (min_le_left _ _)
    obtain ⟨L2, _, _, hL2⟩ := ct_any hc2 hr (min_le_right _ _)
    have hall := hL1.append hL2 hdisj
    exact ⟨(L1 ++ L2).length, by simp only [List.length_append]; omega,
      od_has hall.toHasOfDiam⟩
  refine ⟨hex, fun M => ?_⟩
  let Kn : ℕ := max (3 * M) 4; let K : ℝ := (Kn : ℝ)
  have hK4 : (4 : ℝ) ≤ K := by dsimp [K, Kn]; exact_mod_cast le_max_right (3 * M) 4
  have hKM : 3 * (M : ℝ) ≤ K := by dsimp [K, Kn]; exact_mod_cast le_max_left (3 * M) 4
  have hK_pos : 0 < K := by linarith
  let a := pt 0 0; let b := pt 1 0; let c := pt (1 / K) (1 / K ^ 2); let d := pt 0 (1 / K)
  let Q : Set Plane := tri a b c ∪ tri a c d
  have hc1 : 0 < cross a b c := by
    have : cross a b c = 1 / K ^ 2 := by simp [a, b, c, cross, px_pt, py_pt]
    rw [this]; positivity
  have hc2 : 0 < cross a c d := by
    have : cross a c d = 1 / K ^ 2 := by simp [a, c, d, cross, px_pt, py_pt]; ring
    rw [this]; positivity
  have hdisj : Disjoint (interior (tri a b c)) (interior (tri a c d)) :=
    dj_sp hc1.ne' (u := c) (v := a)
      (fun e => by have := congrArg px e; simp [a, c, px_pt] at this; linarith)
      (by unfold cross; linarith)
      (by rw [cs01, cs12]; linarith)
      (by unfold cross; linarith)
      (by unfold cross; linarith)
      (by unfold cross; linarith)
      (by rw [cs01]; linarith)
  have hc_int : c ∈ interior (tri a b d) := by
    have hcabd : 0 < cross a b d := by
      have : cross a b d = 1 / K := by simp [a, b, d, cross, px_pt, py_pt]
      rw [this]; positivity
    rw [it_pos hcabd]
    have hKne := hK_pos.ne'
    have e1 : cross b d c = (K - 2) / K ^ 2 := by
      unfold cross; simp only [b, d, c, px_pt, py_pt]; field_simp; ring
    have e2 : cross d a c = 1 / K ^ 2 := by
      unfold cross; simp only [d, a, c, px_pt, py_pt]; field_simp; ring
    have e3 : cross a b c = 1 / K ^ 2 := by unfold cross; simp only [a, b, c, px_pt, py_pt]; ring
    exact ⟨by rw [e1]; exact div_pos (by linarith) (by positivity),
      by rw [e2]; positivity, by rw [e3]; positivity⟩
  have hQ : IsNonconvexSimpleQuadrilateral Q :=
    ⟨a, b, c, d, (nt_c a b c).mpr hc1.ne',
      (nt_c a c d).mpr hc2.ne', hdisj, hc_int, rfl⟩
  obtain ⟨m₀, _, hm₀⟩ := hex Q hQ
  refine ⟨Q, hQ, le_csInf ⟨m₀, hm₀⟩ fun m ⟨T, r, hr, hnd, hpw, hunion, hdiam⟩ => ?_⟩
  have hdQ : d ∈ Q := Or.inr ct2; rw [← hunion] at hdQ
  obtain ⟨kd, hdk⟩ := Set.mem_iUnion.mp hdQ
  have hTk_conv : Convex ℝ (T kd) := by
    obtain ⟨p0, p1, p2, _, heq⟩ := hnd kd; rw [heq]; exact convex_convexHull ℝ _
  have hTk_sub : T kd ⊆ Q := by rw [← hunion]; exact Set.subset_iUnion T kd
  have hQ_box : ∀ p ∈ Q, 0 ≤ px p ∧ 0 ≤ py p ∧ py p ≤ 1 / K := by
    have h1 : 1 / K ^ 2 ≤ 1 / K := (one_div_le_one_div (by positivity) hK_pos).mpr
      (by rw [sq]; exact le_mul_of_one_le_left hK_pos.le (by linarith))
    have hbox : Convex ℝ {p : Plane | 0 ≤ px p ∧ 0 ≤ py p ∧ py p ≤ 1 / K} :=
      fun _ hx _ hy _ _ s t hst =>
        ⟨add_nonneg (mul_nonneg s hx.1) (mul_nonneg t hy.1),
         add_nonneg (mul_nonneg s hx.2.1) (mul_nonneg t hy.2.1),
         by calc _ ≤ _ * (1 / K) + _ * (1 / K) :=
                 add_le_add (mul_le_mul_of_nonneg_left hx.2.2 s)
                   (mul_le_mul_of_nonneg_left hy.2.2 t)
              _ = 1 / K := by rw [← add_mul, hst, one_mul]⟩
    rintro p (hp | hp)
    · refine convexHull_min ?_ hbox hp
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      have h1K2 : 1 / K ^ 2 ≤ 1 / K := h1
      have h0K : (0 : ℝ) ≤ 1 / K := by positivity
      have h0K2 : (0 : ℝ) ≤ 1 / K ^ 2 := by positivity
      rcases hz with rfl | rfl | rfl
      · exact ⟨(px_pt 0 0).symm.le, (py_pt 0 0).symm.le, (py_pt 0 0).symm ▸ h0K⟩
      · exact ⟨(px_pt 1 0).symm ▸ zero_le_one, (py_pt 1 0).symm.le, (py_pt 1 0).symm ▸ h0K⟩
      · exact ⟨(px_pt _ _).symm ▸ h0K, (py_pt _ _).symm ▸ h0K2, (py_pt _ _).symm ▸ h1K2⟩
    · refine convexHull_min ?_ hbox hp
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      have h1K2 : 1 / K ^ 2 ≤ 1 / K := h1
      have h0K : (0 : ℝ) ≤ 1 / K := by positivity
      have h0K2 : (0 : ℝ) ≤ 1 / K ^ 2 := by positivity
      rcases hz with rfl | rfl | rfl
      · exact ⟨(px_pt 0 0).symm.le, (py_pt 0 0).symm.le, (py_pt 0 0).symm ▸ h0K⟩
      · exact ⟨(px_pt _ _).symm ▸ h0K, (py_pt _ _).symm ▸ h0K2, (py_pt _ _).symm ▸ h1K2⟩
      · exact ⟨(px_pt 0 (1 / K)).symm.le, (py_pt 0 (1 / K)).symm ▸ h0K, (py_pt 0 (1 / K)).symm.le⟩
  have hvis : ∀ p ∈ T kd, px p ≤ 2 / K := fun p hp => by
    by_contra hgt
    have hpx_gt : 2 / K < px p := not_le.mp hgt
    have hpx_pos : 0 < px p := lt_trans (by positivity) hpx_gt; have hpb := hQ_box p (hTk_sub hp)
    let t := (1 / K) / px p
    have ht0 : 0 < t := by positivity
    have ht_half : t < 1 / 2 := by
      dsimp [t]; rw [div_lt_iff₀ hpx_pos]
      have : 1 / K = (1 / 2 : ℝ) * (2 / K) := by ring
      linarith
    let z := (1 - t) • d + t • p
    have hzQ : z ∈ Q := hTk_sub (hTk_conv hdk hp (by linarith) ht0.le (by ring))
    have hxz : px z = 1 / K := by simp only [z, d, px_add, px_smul, px_pt, t]; field_simp; ring
    have hyz : 1 / K ^ 2 < py z := by
      have h1 : 1 / (2 * K) < py z := by
        simp only [z, d, py_add, py_smul, py_pt]
        have hmul : (1 / 2 : ℝ) * (1 / K) < (1 - t) * (1 / K) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
        have hnn : 0 ≤ t * py p := mul_nonneg ht0.le hpb.2.1
        rw [show (1 : ℝ) / (2 * K) = (1 / 2) * (1 / K) by ring]; linarith
      have h2 : 1 / K ^ 2 < 1 / (2 * K) :=
        (one_div_lt_one_div (by positivity) (by positivity)).mpr
          (by rw [sq]; exact mul_lt_mul_of_pos_right (by linarith) hK_pos)
      linarith
    rcases hzQ with hz1 | hz2
    · have hge := ((mt_pos hc1 z).mp hz1).1
      have : cross b c z = -(1 - 1 / K) * (py z - 1 / K ^ 2) := by
        unfold cross; rw [hxz]; simp [b, c, px_pt, py_pt]; ring
      rw [this] at hge
      have h1K : 1 / K < 1 := (div_lt_one hK_pos).mpr (by linarith)
      linarith [mul_pos (show 0 < 1 - 1 / K by linarith) (show 0 < py z - 1 / K ^ 2 by linarith)]
    · have hge := ((mt_pos hc2 z).mp hz2).1
      have : cross c d z = -(1 / K) * (py z - 1 / K ^ 2) := by
        unfold cross; rw [hxz]; simp only [c, d, px_pt, py_pt]; ring
      rw [this] at hge
      linarith [mul_pos (one_div_pos.mpr hK_pos) (show 0 < py z - 1 / K ^ 2 by linarith)]
  have hr_le : r ≤ 3 / K := by
    rw [← hdiam kd]
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun p hp q hq => ?_
    have pb := hQ_box p (hTk_sub hp); have qb := hQ_box q (hTk_sub hq)
    have px2 := hvis p hp; have qx2 := hvis q hq; have d1 := d_le_add p q
    have dx : |px p - px q| ≤ 2 / K := abs_le.mpr ⟨by linarith, by linarith⟩
    have dy : |py p - py q| ≤ 1 / K := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [show 2 / K + 1 / K = 3 / K by ring]
  have hseg : segment ℝ a b ⊆ Q := fun z hz => Or.inl (by
    rw [← convexHull_pair] at hz
    exact convexHull_mono (fun w hw => by
      rcases Set.mem_insert_iff.mp hw with rfl | h
      · simp
      · rw [Set.mem_singleton_iff.mp h]; simp) hz)
  have hcov := seg_cover_bound ⟨hr, T, hnd, hpw, hunion, hdiam⟩ hseg
  have hdab : dist a b = 1 :=
    (sq_eq_sq₀ dist_nonneg zero_le_one).mp (by rw [dsq_eq]; simp [a, b, px_pt, py_pt])
  rw [hdab] at hcov
  have hmr : (1 : ℝ) ≤ (m : ℝ) * (3 / K) :=
    hcov.trans (mul_le_mul_of_nonneg_left hr_le (Nat.cast_nonneg m))
  have hK3m : K ≤ 3 * (m : ℝ) := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) * 3 / K := by rwa [← mul_div_assoc] at hmr
    have := (le_div_iff₀ hK_pos).mp h1; linarith
  exact_mod_cast (show (M : ℝ) ≤ (m : ℝ) by linarith)

/-! ### Module 8: Main public theorems -/

/-- **Theorem 1 (Exact equidiameter spectrum of a triangle)**: a non-degenerate triangle `T` in
`ℝ²` admits an equidiameter triangular dissection of common diameter `r` if and only if
`0 < r ≤ diam(T)`. -/
theorem triangle_equidiameter_spectrum {T : Set Plane} (hT : IsNondegenerateTriangle T)
    (r : ℝ) :
    (∃ m : ℕ, 1 ≤ m ∧ HasEquidiameterTriangulationOfDiam T m r) ↔
      0 < r ∧ r ≤ Metric.diam T := by
  rcases hT with ⟨a, b, c, hnc, rfl⟩
  have hcr := (nt_c a b c).mp hnc
  constructor
  · rintro ⟨m, hm, hr, F, _, _, hunion, hdiam⟩; refine ⟨hr, ?_⟩
    let i0 : Fin m := ⟨0, by omega⟩
    rw [← hdiam i0]
    exact Metric.diam_mono (by rw [← hunion]; exact Set.subset_iUnion F i0) (bd_tr a b c)
  · rintro ⟨hr, hrd⟩
    obtain ⟨L, h1, _, hL⟩ := ct_any hcr hr hrd; exact ⟨L.length, h1, hL.toHasOfDiam⟩

/-- **Theorem 2 (Convex `n`-gon continuum equidiameter spectrum)**: every strictly convex `n`-gon
`P` (`n ≥ 3`) admits a threshold `r₀ > 0` such that `P` has an equidiameter triangular dissection
of common diameter `r` for every `r ∈ (0, r₀]`. -/
theorem convex_ngon_equidiameter_spectrum {n : ℕ} (hn : 3 ≤ n) {P : Set Plane}
    (hP : IsConvexNGon n P) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ m : ℕ, 1 ≤ m ∧ HasEquidiameterTriangulationOfDiam P m r := by
  obtain ⟨v, hv, rfl⟩ := cw_ng hn hP; obtain ⟨hcr, hpw, hunion⟩ := ccw_vfan hn hv
  let Δ (j : Fin (n - 2)) : Set Plane :=
    tri (v ⟨0, by omega⟩) (v ⟨j.1 + 1, by omega⟩) (v ⟨j.1 + 2, by omega⟩)
  have hd_pos : ∀ j : Fin (n - 2), 0 < Metric.diam (Δ j) := fun j =>
    lt_of_lt_of_le (dist_pos.mpr (show v ⟨0, by omega⟩ ≠ v ⟨j.1 + 1,
      by omega⟩ from fun e => (hcr j).ne' (by rw [e]; unfold cross; ring)))
      (by dsimp [Δ]; rw [dm_tr]; exact le_max_left _ _)
  obtain ⟨j0, _, hmin⟩ := (Finset.univ : Finset (Fin (n - 2))).exists_min_image
    (fun j => Metric.diam (Δ j)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨Metric.diam (Δ j0), hd_pos j0, fun r hr hrr0 => ?_⟩
  have hcut : ∀ j : Fin (n - 2), ∃ L : List (Plane × Plane × Plane),
      1 ≤ L.length ∧ TriCut (Δ j) r L := fun j => by
    obtain ⟨L, h1, _, hL⟩ := ct_any (hcr j).ne' hr (hrr0.trans (hmin j (Finset.mem_univ j)))
    exact ⟨L, h1, hL⟩
  choose L hL1 hL using hcut
  have hall := (TriCut.biUnion_fin hr hL hpw).cg_s hunion
  let i0 : Fin (n - 2) := ⟨0, by omega⟩
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil (L i0) (List.ne_nil_of_length_pos (hL1 i0))
  exact ⟨_, List.length_pos_of_mem (List.mem_flatMap.mpr ⟨i0, List.mem_finRange i0, ht⟩),
    hall.toHasOfDiam⟩

/-- **Theorem 3 (Thin-regime linear `64 * n` upper bound)**: every strictly convex `n`-gon `P`
(`n ≥ 3`) contained in a strip of width at most `diam(P) / (10 * n)` admits an equidiameter
triangular dissection into at most `64 * n` non-degenerate triangles. -/
theorem thin_convex_ngon_linear_upper_bound {n : ℕ} (hn : 3 ≤ n) {P : Set Plane}
    (hP : IsConvexNGon n P) {u : Plane} (hu : ‖u‖ = 1)
    (hstrip : ∀ x ∈ P, ∀ y ∈ P,
      |@inner ℝ Plane _ u (x - y)| ≤ Metric.diam P / (10 * (n : ℝ))) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 64 * n ∧ HasEquidiameterTriangulation P m :=
  strip_bd hn hP hu hstrip

/-- **Theorem 4 (Uniform polynomial `704 * n ^ 3` upper bound)**: for every `n ≥ 3` and every
strictly convex `n`-gon `P` in `ℝ²`, `P` admits an equidiameter triangular dissection into `m`
non-degenerate triangles with `1 ≤ m ≤ 704 * n ^ 3`, uniformly across all shapes and aspect
ratios. -/
theorem convex_ngon_equidiameter_upper_bound {n : ℕ} (hn : 3 ≤ n) {P : Set Plane}
    (hP : IsConvexNGon n P) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 704 * n ^ 3 ∧ HasEquidiameterTriangulation P m :=
  unif_bd hn hP

/-- **Theorem 5 (Affirmative resolution of MathOverflow 392596)**: for every `n ≥ 3` there exists
a finite upper bound `B = B(n)` depending only on `n` such that every strictly convex `n`-gon in
the Euclidean plane can be partitioned into `1 ≤ m ≤ B` equal-diameter non-degenerate triangles. -/
theorem mathoverflow_392596 :
    ∀ n : ℕ, 3 ≤ n →
      ∃ B : ℕ, ∀ P : Set Plane, IsConvexNGon n P →
        ∃ m : ℕ, 1 ≤ m ∧ m ≤ B ∧ HasEquidiameterTriangulation P m :=
  fun n hn => ⟨704 * n ^ 3, fun _ hP => unif_bd hn hP⟩

/-- **Theorem 6 (Universal `n - 2` lower bound and sharpness)**: for every `n ≥ 3`, every
equidiameter triangular dissection (allowing arbitrary Steiner points and non-conforming
T-junctions) of any strictly convex `n`-gon uses at least `n - 2` triangles, and equality
`minEquidiameterTriangles P = n - 2` is attained for every `n ≥ 3`. -/
theorem convex_ngon_min_lower_bound_and_sharp (n : ℕ) (hn : 3 ≤ n) :
    (∀ P : Set Plane, IsConvexNGon n P → ∀ m : ℕ, HasEquidiameterTriangulation P m → n - 2 ≤ m) ∧
    (∃ P : Set Plane, IsConvexNGon n P ∧ minEquidiameterTriangles P = n - 2) :=
  ⟨fun _ hP _ hm => ngon_lb hn hP hm, exists_ngon_sub2 hn⟩

/-- **Theorem 7 (Exact two-triangle characterization for convex quadrilaterals)**: a strictly
convex quadrilateral `P = conv V` admits a `2`-triangle equidiameter dissection if and only if
`diam(P)` is attained either by an internal diagonal (`[u, w]` with `P \ [u, w]` disconnecting
`V \ {u, w}`) or by two distinct boundary edges of `P`. -/
theorem convex_quadrilateral_two_iff {P : Set Plane} (hP : IsConvexNGon 4 P) :
    HasEquidiameterTriangulation P 2 ↔
      ∃ v : Fin 4 → Plane, Function.Injective v ∧ P = convexHull ℝ (Set.range v) ∧
        (∀ i j k : Fin 4, i < j → j < k →
          0 < ((v j).ofLp 0 - (v i).ofLp 0) * ((v k).ofLp 1 - (v i).ofLp 1) -
              ((v j).ofLp 1 - (v i).ofLp 1) * ((v k).ofLp 0 - (v i).ofLp 0)) ∧
        (Metric.diam P = dist (v 0) (v 2) ∨
         Metric.diam P = dist (v 1) (v 3) ∨
         ∃ i j : Fin 4, i ≠ j ∧
           dist (v i) (v ⟨(i.1 + 1) % 4, Nat.mod_lt _ (Nat.succ_pos 3)⟩) = Metric.diam P ∧
           dist (v j) (v ⟨(j.1 + 1) % 4, Nat.mod_lt _ (Nat.succ_pos 3)⟩) = Metric.diam P) := by
  constructor
  · intro h2
    obtain ⟨v, hv, rfl⟩ := cw_ng (by omega) hP
    exact ⟨v, cw_ij (by omega) hv, rfl, hv, (q2_iff hv).mp h2⟩
  · rintro ⟨v, _, rfl, hv, hcond⟩; exact (q2_iff hv).mpr hcond

/-- **Theorem 8 (Convex quadrilateral classification and refutation of Note 1)**: every strictly
convex quadrilateral satisfies `2 ≤ minEquidiameterTriangles P ≤ 4`, whereas the integer strictly
convex quadrilateral `conv {(0, 0), (8, 0), (7, 3), (6, 5)}` admits no equidiameter dissection into
at most `3` triangles and satisfies `minEquidiameterTriangles Q = 4`. -/
theorem convex_quadrilateral_classification_and_note1_refutation :
    (∀ P : Set Plane, IsConvexNGon 4 P →
      2 ≤ minEquidiameterTriangles P ∧ minEquidiameterTriangles P ≤ 4) ∧
    (let Q : Set Plane := convexHull ℝ
        ({(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0],
          (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![8, 0],
          (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![7, 3],
          (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![6, 5]} : Set Plane);
      IsConvexNGon 4 Q ∧ (∀ m ≤ 3, ¬ HasEquidiameterTriangulation Q m) ∧
        minEquidiameterTriangles Q = 4) := by
  refine ⟨fun P hP => ?_, ?_⟩
  · obtain ⟨m, _, hm4, hm⟩ := q_le4 hP
    exact ⟨le_csInf ⟨m, hm⟩ fun k hk => ngon_lb (by omega) hP hk,
      (Nat.sInf_le hm).trans hm4⟩
  · have hset : ({(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0],
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![8, 0],
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![7, 3],
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![6, 5]} : Set Plane) = Set.range q4V := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]; constructor
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
      · rintro ⟨i, rfl⟩; rcases f4c i with rfl | rfl | rfl | rfl <;> simp [q4V, pt]
    dsimp only; rw [hset]; exact note1_rf

/-- **Theorem 9 (Exact minimax numbers `f(3) = 1` and `f(4) = 4`)**. -/
theorem minimaxEquidiameterTriangles_three_and_four :
    minimaxEquidiameterTriangles 3 = 1 ∧ minimaxEquidiameterTriangles 4 = 4 := by
  have h3_eq : ∀ P : Set Plane, IsConvexNGon 3 P → minEquidiameterTriangles P = 1 := fun P hP => by
    obtain ⟨v, hv, rfl⟩ := cw_ng (by omega) hP
    have hset : Set.range v = ({v 0, v 1, v 2} : Set Plane) := by
      ext z; simp only [Set.mem_range]
      exact ⟨fun ⟨i, hi⟩ => by fin_cases i <;> simp [← hi],
        fun h => h.elim (fun e => ⟨0, e.symm⟩)
          (fun h' => h'.elim (fun e => ⟨1, e.symm⟩) (fun e => ⟨2, e.symm⟩))⟩
    have hcr := hv 0 1 2 (by omega) (by omega)
    have hd : 0 < Metric.diam (tri (v 0) (v 1) (v 2)) := lt_of_lt_of_le
      (dist_pos.mpr (show v 0 ≠ v 1 from fun e => hcr.ne' (by rw [e]; unfold cross; ring)))
      (by rw [dm_tr]; exact le_max_left _ _)
    have h1 : HasEquidiameterTriangulation (convexHull ℝ (Set.range v)) 1 := by
      rw [hset]
      exact od_has (TriCut.single hd hcr.ne' rfl).toHasOfDiam
    exact le_antisymm (Nat.sInf_le h1)
      (le_csInf ⟨1, h1⟩ fun m hm => ngon_lb (by omega) hP hm)
  refine ⟨?_, ?_⟩
  · obtain ⟨P₀, hP₀, _⟩ := exists_ngon_sub2 (n := 3) (by omega)
    have hbdd : BddAbove {m : ℕ | ∃ P, IsConvexNGon 3 P ∧ minEquidiameterTriangles P = m} :=
      ⟨1, by rintro _ ⟨P, hP, rfl⟩; exact (h3_eq P hP).le⟩
    exact le_antisymm
      (csSup_le ⟨1, P₀, hP₀, h3_eq P₀ hP₀⟩ (by rintro _ ⟨P, hP, rfl⟩; exact (h3_eq P hP).le))
      (le_csSup hbdd ⟨P₀, hP₀, h3_eq P₀ hP₀⟩)
  · obtain ⟨hQ, _, hQ4⟩ := note1_rf
    have hbdd : BddAbove {m : ℕ | ∃ P, IsConvexNGon 4 P ∧ minEquidiameterTriangles P = m} :=
      ⟨4, by rintro _ ⟨P, hP, rfl⟩
             exact (convex_quadrilateral_classification_and_note1_refutation.1 P hP).2⟩
    exact le_antisymm
      (csSup_le ⟨4, _, hQ, hQ4⟩ (by
        rintro _ ⟨P, hP, rfl⟩
        exact (convex_quadrilateral_classification_and_note1_refutation.1 P hP).2))
      (le_csSup hbdd ⟨_, hQ, hQ4⟩)

/-- **Theorem 10 (Two-sided minimax bounds `2 * n - 5 ≤ f(n) ≤ 704 * n ^ 3` for all `n ≥ 5`)**. -/
theorem minimaxEquidiameterTriangles_bounds (n : ℕ) (hn : 5 ≤ n) :
    2 * n - 5 ≤ minimaxEquidiameterTriangles n ∧
    minimaxEquidiameterTriangles n ≤ 704 * n ^ 3 := by
  have hup : ∀ P : Set Plane, IsConvexNGon n P → minEquidiameterTriangles P ≤ 704 * n ^ 3 :=
    fun P hP => by
      obtain ⟨m, _, hmB, hm⟩ := unif_bd (by omega) hP; exact (Nat.sInf_le hm).trans hmB
  have hbdd : BddAbove {m : ℕ | ∃ P, IsConvexNGon n P ∧ minEquidiameterTriangles P = m} :=
    ⟨704 * n ^ 3, by rintro _ ⟨P, hP, rfl⟩; exact hup P hP⟩
  obtain ⟨P₀, hP₀, _, hlo⟩ := ngon_2n5 hn
  exact ⟨hlo.trans (le_csSup hbdd ⟨P₀, hP₀, rfl⟩),
    csSup_le ⟨_, P₀, hP₀, rfl⟩ (by rintro _ ⟨P, hP, rfl⟩; exact hup P hP)⟩

/-- **Theorem 11 (Diameter collapse for convex `n`-gons)**: for every `n ≥ 6` there exists a
strictly convex `n`-gon `P` whose every equidiameter triangular dissection has common diameter
strictly below `(4 / (n - 1)) * diam(P)`. -/
theorem convex_ngon_diameter_collapse (n : ℕ) (hn : 6 ≤ n) :
    ∃ P : Set Plane, IsConvexNGon n P ∧
      ∀ m : ℕ, ∀ r : ℝ, HasEquidiameterTriangulationOfDiam P m r →
        r < (4 / ((n - 1 : ℕ) : ℝ)) * Metric.diam P :=
  ngon_coll hn

/-- **Theorem 12 (Sharpness of convexity: unboundedness for non-convex simple quadrilaterals)**:
every non-convex simple quadrilateral admits an equidiameter triangular dissection, yet for every
`M : ℕ` there exists a non-convex simple quadrilateral `Q` with
`M ≤ minEquidiameterTriangles Q`. -/
theorem nonconvex_simple_quadrilateral_unbounded :
    (∀ Q : Set Plane, IsNonconvexSimpleQuadrilateral Q →
      ∃ m : ℕ, 1 ≤ m ∧ HasEquidiameterTriangulation Q m) ∧
    (∀ M : ℕ, ∃ Q : Set Plane, IsNonconvexSimpleQuadrilateral Q ∧
      M ≤ minEquidiameterTriangles Q) :=
  ncvx_unb

end Mathoverflow392596
