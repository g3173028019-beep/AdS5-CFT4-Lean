import AdS5CFT4.SUSY.Lorentz
import Mathlib.Tactic.Module

/-! # Same real (4,2) ambient geometry, two different invariant loci
In null ambient coordinates (X⁺,x,X⁻), the quadratic form is x·x−X⁺X⁻
with x·x of Lorentz signature (−,+,+,+). The level −L² is the embedded
AdS₅ hyperboloid, not its universal cover; the nonzero null rays are the
compactified boundary. On the X⁺≠0 patch we compute actual four-dimensional
translations and special conformal maps. Shared symmetry alone is not a
bulk-boundary equivalence. These six ambient coordinates are unrelated to
the internal real scalar six.
-/
noncomputable section
namespace AdS5CFT4.SUSY.Conformal
abbrev Vec := Fin 4 → ℝ
abbrev Ambient := ℝ × (Vec × ℝ)

def dot (u v : Vec) : ℝ := -(u 0*v 0) + u 1*v 1 + u 2*v 2 + u 3*v 3

theorem dot_symm (u v : Vec) : dot u v = dot v u := by unfold dot; ring
@[simp] theorem dot_add_left (u v w : Vec) : dot (u+v) w = dot u w+dot v w := by simp [dot]; ring
@[simp] theorem dot_add_right (u v w : Vec) : dot u (v+w) = dot u v+dot u w := by simp [dot]; ring
@[simp] theorem dot_smul_left (c : ℝ) (u v : Vec) : dot (c • u) v = c*dot u v := by
  simp [dot,smul_eq_mul]; ring
@[simp] theorem dot_smul_right (c : ℝ) (u v : Vec) : dot u (c • v) = c*dot u v := by
  simp [dot,smul_eq_mul]; ring
@[simp] theorem dot_zero_right (u : Vec) : dot u 0 = 0 := by simp [dot]
@[simp] theorem dot_zero_left (u : Vec) : dot 0 u = 0 := by simp [dot]
@[simp] theorem dot_neg_left (u v : Vec) : dot (-u) v = -dot u v := by simp [dot]; ring
@[simp] theorem dot_neg_right (u v : Vec) : dot u (-v) = -dot u v := by simp [dot]; ring

def form (X : Ambient) : ℝ := dot X.2.1 X.2.1 - X.1*X.2.2
def ads (L : ℝ) : Set Ambient := {X | form X = -L^2}
def cone : Set Ambient := {X | form X = 0 ∧ X ≠ 0}
def boundary (x : Vec) : Ambient := (1, x, dot x x)
def patch (X : Ambient) : Vec := X.1⁻¹ • X.2.1
def sameRay (X Y : Ambient) : Prop := ∃ c : ℝ, c ≠ 0 ∧ Y=c • X

theorem boundary_null (x : Vec) : boundary x ∈ cone := by
  refine ⟨by simp [form,boundary], ?_⟩
  intro h
  have h' : (1 : ℝ) = 0 := congrArg Prod.fst h
  exact one_ne_zero h'

theorem patch_rescaling (c : ℝ) (hc : c ≠ 0) (X : Ambient) : patch (c • X) = patch X := by
  change (c*X.1)⁻¹ • (c • X.2.1) = _
  simp [patch, smul_smul, mul_inv_rev, hc, mul_assoc]

theorem null_ray_boundary_chart (X : Ambient) (hx : form X=0) (hp : X.1 ≠ 0) :
    sameRay (boundary (patch X)) X := by
  refine ⟨X.1, hp, ?_⟩
  have hxx : dot X.2.1 X.2.1 = X.1*X.2.2 := sub_eq_zero.mp hx
  apply Prod.ext
  · simp [boundary]
  · apply Prod.ext
    · simp [boundary,patch,smul_smul,hp]
    · simp [boundary,patch,hxx,smul_eq_mul,hp]

def translate (a : Vec) (X : Ambient) : Ambient :=
  (X.1, X.2.1+X.1 • a, X.2.2+2*dot a X.2.1+X.1*dot a a)

def invert (X : Ambient) : Ambient := (X.2.2, X.2.1, X.1)
def special (b : Vec) (X : Ambient) : Ambient := invert (translate b (invert X))
def dilate (r : ℝ) (X : Ambient) : Ambient := (r⁻¹*X.1, X.2.1, r*X.2.2)

theorem translate_form (a : Vec) (X : Ambient) : form (translate a X)=form X := by
  simp [form,translate,dot_symm X.2.1 a]; ring
@[simp] theorem invert_form (X : Ambient) : form (invert X) = form X := by simp [form,invert,mul_comm]
theorem special_form (b : Vec) (X : Ambient) : form (special b X)=form X := by
  simp [special,translate_form]
theorem dilation_form (r : ℝ) (hr : r ≠ 0) (X : Ambient) : form (dilate r X)=form X := by
  simp [form,dilate]; field_simp [hr]
theorem translate_comp (a b : Vec) (X : Ambient) : translate a (translate b X)=translate (b+a) X := by
  refine Prod.ext ?_ ?_
  · rfl
  apply Prod.ext
  · simp [translate, smul_add, add_assoc]
  · simp [translate,dot_symm b a]; ring
theorem translate_inv (a : Vec) (X : Ambient) : translate (-a) (translate a X)=X := by
  rw [translate_comp]; simp [translate]
theorem special_inv (b : Vec) (X : Ambient) : special (-b) (special b X)=X := by
  change invert (translate (-b) (translate b (invert X)))=X
  rw [translate_inv]; rfl

theorem ads_and_cone (L : ℝ) (a : Vec) (X : Ambient) :
    (translate a X ∈ ads L ↔ X ∈ ads L) ∧ (special a X ∈ ads L ↔ X ∈ ads L) ∧
    (translate a X ∈ cone ↔ X ∈ cone) ∧ (special a X ∈ cone ↔ X ∈ cone) := by
  have t0 (u : Vec) : translate u 0 = 0 := by simp [translate]
  have s0 (u : Vec) : special u 0 = 0 := by simp [special,invert,translate]
  have ht : translate a X = 0 ↔ X = 0 := ⟨fun h ↦ by rw [← translate_inv a X,h,t0],
    fun h ↦ by rw [h,t0]⟩
  have hs : special a X = 0 ↔ X = 0 := ⟨fun h ↦ by rw [← special_inv a X,h,s0],fun h ↦ by rw [h,s0]⟩
  simp [ads,cone,translate_form,special_form,ht,hs]

theorem boundary_translation (a x : Vec) : translate a (boundary x)=boundary (x+a) := by
  refine Prod.ext ?_ ?_
  · rfl
  apply Prod.ext
  · simp [translate,boundary]
  · simp [translate,boundary,dot_symm x a]; ring

def denominator (b x : Vec) := 1+2*dot b x+dot x x*dot b b

/-- Division is used only on this open chart; at a pole the linear ambient
isometry is still regular, while this affine boundary patch is not. -/
theorem boundary_special_chart (b x : Vec) :
    ((special b (boundary x)).1 ≠ 0 ↔ denominator b x ≠ 0) ∧
    (denominator b x ≠ 0 → patch (special b (boundary x)) =
       (denominator b x)⁻¹ • (x + dot x x • b)) :=
  ⟨Iff.rfl, fun _ ↦ rfl⟩

#print axioms ads_and_cone
#print axioms null_ray_boundary_chart
#print axioms boundary_special_chart
end AdS5CFT4.SUSY.Conformal
