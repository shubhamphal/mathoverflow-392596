module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

namespace Mathoverflow392596

abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

def IsConvexNGon (n : ℕ) (P : Set Plane) : Prop :=
  ∃ V : Finset Plane, V.card = n ∧
    (∀ v ∈ V, v ∉ convexHull ℝ (V.erase v : Set Plane)) ∧
    P = convexHull ℝ (V : Set Plane)

def IsNondegenerateTriangle (T : Set Plane) : Prop :=
  ∃ a b c : Plane, ¬ Collinear ℝ ({a, b, c} : Set Plane) ∧ T = convexHull ℝ ({a, b, c} : Set Plane)

def HasEquidiameterTriangulationOfDiam (P : Set Plane) (m : ℕ) (r : ℝ) : Prop :=
  0 < r ∧ ∃ T : Fin m → Set Plane,
    (∀ i, IsNondegenerateTriangle (T i)) ∧
    Pairwise (fun i j => Disjoint (interior (T i)) (interior (T j))) ∧
    (⋃ i, T i) = P ∧
    (∀ i, Metric.diam (T i) = r)

def HasEquidiameterTriangulation (P : Set Plane) (m : ℕ) : Prop :=
  ∃ (T : Fin m → Set Plane) (r : ℝ),
    0 < r ∧
    (∀ i, IsNondegenerateTriangle (T i)) ∧
    Pairwise (fun i j => Disjoint (interior (T i)) (interior (T j))) ∧
    (⋃ i, T i) = P ∧
    (∀ i, Metric.diam (T i) = r)

def IsNonconvexSimpleQuadrilateral (Q : Set Plane) : Prop :=
  ∃ a b c d : Plane,
    ¬ Collinear ℝ ({a, b, c} : Set Plane) ∧
    ¬ Collinear ℝ ({a, c, d} : Set Plane) ∧
    Disjoint (interior (convexHull ℝ ({a, b, c} : Set Plane)))
      (interior (convexHull ℝ ({a, c, d} : Set Plane))) ∧
    c ∈ interior (convexHull ℝ ({a, b, d} : Set Plane)) ∧
    Q = convexHull ℝ ({a, b, c} : Set Plane) ∪ convexHull ℝ ({a, c, d} : Set Plane)

noncomputable def minEquidiameterTriangles (P : Set Plane) : ℕ :=
  sInf {m : ℕ | HasEquidiameterTriangulation P m}

noncomputable def minimaxEquidiameterTriangles (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ P : Set Plane, IsConvexNGon n P ∧ minEquidiameterTriangles P = m}

theorem triangle_equidiameter_spectrum {T : Set Plane} (hT : IsNondegenerateTriangle T)
    (r : ℝ) :
    (∃ m : ℕ, 1 ≤ m ∧ HasEquidiameterTriangulationOfDiam T m r) ↔
      0 < r ∧ r ≤ Metric.diam T := by sorry

theorem convex_ngon_equidiameter_spectrum {n : ℕ} (hn : 3 ≤ n) {P : Set Plane}
    (hP : IsConvexNGon n P) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∃ m : ℕ, 1 ≤ m ∧ HasEquidiameterTriangulationOfDiam P m r := by sorry

theorem thin_convex_ngon_linear_upper_bound {n : ℕ} (hn : 3 ≤ n) {P : Set Plane}
    (hP : IsConvexNGon n P) {u : Plane} (hu : ‖u‖ = 1)
    (hstrip : ∀ x ∈ P, ∀ y ∈ P,
      |@inner ℝ Plane _ u (x - y)| ≤ Metric.diam P / (10 * (n : ℝ))) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 64 * n ∧ HasEquidiameterTriangulation P m := by sorry

theorem convex_ngon_equidiameter_upper_bound {n : ℕ} (hn : 3 ≤ n) {P : Set Plane}
    (hP : IsConvexNGon n P) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 704 * n ^ 3 ∧ HasEquidiameterTriangulation P m := by sorry

theorem mathoverflow_392596 :
    ∀ n : ℕ, 3 ≤ n →
      ∃ B : ℕ, ∀ P : Set Plane, IsConvexNGon n P →
        ∃ m : ℕ, 1 ≤ m ∧ m ≤ B ∧ HasEquidiameterTriangulation P m := by sorry

theorem convex_ngon_min_lower_bound_and_sharp (n : ℕ) (hn : 3 ≤ n) :
    (∀ P : Set Plane, IsConvexNGon n P → ∀ m : ℕ, HasEquidiameterTriangulation P m → n - 2 ≤ m) ∧
    (∃ P : Set Plane, IsConvexNGon n P ∧ minEquidiameterTriangles P = n - 2) := by sorry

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
           dist (v j) (v ⟨(j.1 + 1) % 4, Nat.mod_lt _ (Nat.succ_pos 3)⟩) = Metric.diam P) :=
  by sorry

theorem convex_quadrilateral_classification_and_note1_refutation :
    (∀ P : Set Plane, IsConvexNGon 4 P →
      2 ≤ minEquidiameterTriangles P ∧ minEquidiameterTriangles P ≤ 4) ∧
    (let Q : Set Plane := convexHull ℝ
        ({(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0],
          (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![8, 0],
          (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![7, 3],
          (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![6, 5]} : Set Plane);
      IsConvexNGon 4 Q ∧ (∀ m ≤ 3, ¬ HasEquidiameterTriangulation Q m) ∧
        minEquidiameterTriangles Q = 4) := by sorry

theorem minimaxEquidiameterTriangles_three_and_four :
    minimaxEquidiameterTriangles 3 = 1 ∧ minimaxEquidiameterTriangles 4 = 4 := by sorry

theorem minimaxEquidiameterTriangles_bounds (n : ℕ) (hn : 5 ≤ n) :
    2 * n - 5 ≤ minimaxEquidiameterTriangles n ∧
    minimaxEquidiameterTriangles n ≤ 704 * n ^ 3 := by sorry

theorem convex_ngon_diameter_collapse (n : ℕ) (hn : 6 ≤ n) :
    ∃ P : Set Plane, IsConvexNGon n P ∧
      ∀ m : ℕ, ∀ r : ℝ, HasEquidiameterTriangulationOfDiam P m r →
        r < (4 / ((n - 1 : ℕ) : ℝ)) * Metric.diam P := by sorry

theorem nonconvex_simple_quadrilateral_unbounded :
    (∀ Q : Set Plane, IsNonconvexSimpleQuadrilateral Q →
      ∃ m : ℕ, 1 ≤ m ∧ HasEquidiameterTriangulation Q m) ∧
    (∀ M : ℕ, ∃ Q : Set Plane, IsNonconvexSimpleQuadrilateral Q ∧
      M ≤ minEquidiameterTriangles Q) := by sorry

end Mathoverflow392596
