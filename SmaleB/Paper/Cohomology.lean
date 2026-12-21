import SmaleB.Definitions
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.AlgebraicGeometry.Modules.Presheaf
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Genus via H¹ of the structure sheaf

The additive sheaf cohomology group comes from Mathlib. Multiplication by
a global section acts functorially on it. Restrict scalars along the
structure morphism to get precisely the vector space over the base field.
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace SmaleB.Paper
variable (X : Scheme.{0})

/-- The underlying abelian sheaf of the structure sheaf on the Zariski site. -/
abbrev Oadd : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  (sheafCompose _ (forget₂ RingCat AddCommGrpCat)).obj X.ringCatSheaf

attribute [local instance] HasExt.standard
/-- H¹(X, 𝒪_X), before choosing the base field action. -/
abbrev H1 : Type 1 := Sheaf.H (Oadd X) 1

def resTop (U : X.Opensᵒᵖ) : Γ(X, ⊤) →+* Γ(X, U.unop) :=
  (X.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op).hom

/-- Multiplication by a global section, on each open by its restriction. -/
def mulO (a : Γ(X, ⊤)) : Oadd X ⟶ Oadd X where
  hom :=
    { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (resTop X U a))
      naturality := by
        intro U V i
        ext b
        change Γ(X, U.unop) at b
        change resTop X V a * X.presheaf.map i b = X.presheaf.map i (resTop X U a * b)
        rw [map_mul]
        congr 1
        exact (congrArg (fun f : Γ(X, ⊤) ⟶ Γ(X, V.unop) => f a)
          (X.presheaf.map_comp (homOfLE (show U.unop ≤ ⊤ from le_top)).op i)) }

lemma mulO_one : mulO X 1 = 𝟙 (Oadd X) := by
  ext U b
  change Γ(X, U.unop) at b
  change resTop X U 1 * b = b
  rw [map_one, one_mul]

lemma mulO_add (a b : Γ(X, ⊤)) : mulO X (a + b) = mulO X a + mulO X b := by
  ext U x
  change Γ(X, U.unop) at x
  change resTop X U (a + b) * x = resTop X U a * x + resTop X U b * x
  rw [map_add, add_mul]

lemma mulO_mul (a b : Γ(X, ⊤)) : mulO X (a * b) = mulO X b ≫ mulO X a := by
  ext U x
  change Γ(X, U.unop) at x
  change resTop X U (a * b) * x = resTop X U a * (resTop X U b * x)
  rw [map_mul, mul_assoc]

/-- Functoriality of sheaf cohomology on endomorphism rings. -/
def actionOnH1 {C : Type} [Category.{0} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{0}] (F : Sheaf J AddCommGrpCat.{0}) :
    End F →+* AddMonoid.End (Sheaf.H.{1} F 1) where
  toFun f := Sheaf.H.map f 1
  map_one' := by
    ext y
    exact Sheaf.H.map_id_apply y
  map_mul' a b := by
    ext y
    exact Sheaf.H.map_comp_apply b a y
  map_zero' := by
    ext y
    have h := Sheaf.H.map_add_apply (0 : F ⟶ F) 0 y
    rw [zero_add] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm
  map_add' a b := by
    ext y
    exact Sheaf.H.map_add_apply a b y

def mulORing : Γ(X, ⊤) →+* End (Oadd X) where
  toFun := mulO X
  map_one' := mulO_one X
  map_mul' := mulO_mul X
  map_zero' := by
    have h := mulO_add X 0 0
    rw [zero_add] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm
  map_add' := mulO_add X

def actH1 : Γ(X, ⊤) →+* AddMonoid.End (H1 X) :=
  (actionOnH1 (Oadd X)).comp (mulORing X)

/-- Base-field scalars act by pullback of constants and multiplication. -/
abbrev h1Module (π : X ⟶ Spec (.of Qbar)) : Module Qbar (H1 X) :=
  Module.compHom _ ((actH1 X).comp ((Scheme.ΓSpecIso (.of Qbar)).inv ≫ π.appTop).hom)

/-- For a smooth proper geometrically integral curve, this is its genus
(Stacks Project, Tag 0BY6). Cardinal rank does not require a finiteness
hypothesis and does not assign dimension zero to infinite spaces. -/
def cohomologicalGenus {Y : Scheme.{0}} (π : Y ⟶ Spec (.of Qbar)) : Cardinal.{1} :=
  letI := h1Module Y π
  Module.rank Qbar (H1 Y)

/-- The inequality in Theorem B asks for two independent classes in H¹. -/
theorem two_le_genus_iff (π : X ⟶ Spec (.of Qbar)) :
    2 ≤ cohomologicalGenus π ↔
      letI := h1Module X π
      ∃ v : Fin 2 → H1 X, LinearIndependent Qbar v := by
  let _ := h1Module X π
  simpa only [cohomologicalGenus, Nat.cast_ofNat] using
    (natCast_le_rank_iff (R := Qbar) (M := H1 X) (n := 2))

end SmaleB.Paper
