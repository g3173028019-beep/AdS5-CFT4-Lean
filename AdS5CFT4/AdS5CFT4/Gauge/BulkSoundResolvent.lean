import AdS5CFT4.Gauge.BulkSoundGreen
import Mathlib.Analysis.Analytic.Constructions

/-! # An actual two-ended sound resolvent on the closed radial segment

Unknown d=∂ᵤ(Y/u²), normalized to y(1)=1. We solve for d after subtracting
the single compatibility moment from the radial equation. That moment is
the scalar Evans condition; it is calculated from the solved profile. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound
open Complex Set Filter MeasureTheory
open ShearVolterra (Seg)
open scoped Topology ContDiff
abbrev Params := ℂ × ℂ
def con (k : ℂ) : S := k•(1:S)
def den (c : ℂ) := con (alpha c)+xM^2-2
def invDen (c : ℂ) := Ring.inverse (den c)
def rMap (c : ℂ) := con (3*c^4)+c^2•(xM^4-6)+
  (c^2-1)•xM^3+(3*c^4-2*c^2-1)•xM^2+
  (3*c^4-6*c^2+3)•xM+3
def w1 (c : ℂ) := xM*invDen c^3
def w2 (c : ℂ) := xM^2*invDen c^2
def w3 (c : ℂ) := rMap c*invPlus*invDen c^3
def lead (c q : ℂ) := -4*alpha c+4*I*c*q*(alpha c-2)
def vFun (c q : ℂ) := lead c q•w1 c+q^2•w3 c
def bFun (c q : ℂ) := (2*I*c*q)•w2 c
def project (c : ℂ) : EndS := -(ContinuousLinearMap.mul ℂ S (den c^2)).comp green
def iter (c q : ℂ) : EndS := (project c).comp
  (ContinuousLinearMap.mul ℂ S (bFun c q)+(ContinuousLinearMap.mul ℂ S (vFun c q)).comp primitive)
def solveD (c q : ℂ) : S := (Ring.inverse (1-iter c q)) (project c (vFun c q))
def profile (c q : ℂ) : S := 1+primitive (solveD c q)
def drive (c q : ℂ) : S := bFun c q*solveD c q+vFun c q*profile c q
def evans (c q : ℂ) : ℂ := moment (drive c q)
def good (c q : ℂ) := IsUnit (den c) ∧ IsUnit (1-iter c q)
def h1 (c q : ℂ) := moment (w1 c*profile c q)
def h2 (c q : ℂ) := 2*I*c*moment (w2 c*solveD c q)
def h3 (c q : ℂ) := moment (w3 c*profile c q)

theorem evans_split (c q : ℂ) :
    evans c q=lead c q*h1 c q+q*h2 c q+q^2*h3 c q := by
  unfold evans drive bFun vFun h1 h2 h3
  simp only [add_mul,smul_mul_assoc,map_add,map_smul,smul_eq_mul];ring

theorem radial_fixed {c q : ℂ} (ok : good c q) :
    solveD c q=project c (drive c q) := by
  have inv:=Ring.mul_inverse_cancel _ ok.2
  have e:=congrArg (fun T : EndS=>T (project c (vFun c q))) inv
  change solveD c q-iter c q (solveD c q)=project c (vFun c q) at e
  have s : drive c q=bFun c q*solveD c q+vFun c q*(primitive (solveD c q))+vFun c q := by
    unfold drive profile;rw [mul_add,mul_one]; abel
  rw [s,map_add];exact sub_eq_iff_eq_add'.mp e

theorem den_val (c : ℂ) (x : Seg) : den c x=g c x := by change alpha c*1+((x:ℝ):ℂ)^2-2=_;unfold alpha g;ring
theorem iv_val {c : ℂ} (ok : IsUnit (den c)) (x : Seg) : invDen c x = (g c x)⁻¹ := by
  have h:=congrArg (fun W : S=>W x) (Ring.inverse_mul_cancel _ ok)
  change invDen c x*den c x=1 at h;rw [den_val] at h
  exact eq_inv_of_mul_eq_one_left h

theorem center {c : ℂ} (hs : c^2=1/3) : alpha c=0 := by unfold alpha;rw [hs];norm_num
theorem center_coeff {c : ℂ} (hs : c^2=1/3) : bFun c 0=0 ∧ vFun c 0=0 := by
  constructor <;> ext x <;> simp [bFun,vFun,lead,center hs]
theorem center_iter {c : ℂ} (hs : c^2=1/3) : iter c 0=0 := by
  rw [iter,(center_coeff hs).1,(center_coeff hs).2];simp
theorem center_actual {c : ℂ} (hs : c^2=1/3) :
    solveD c 0=0 ∧ profile c 0=1 ∧ evans c 0=0 ∧ h2 c 0=0 := by
  have d : solveD c 0=0 := by rw [solveD,(center_coeff hs).2];simp
  simp [d,profile,evans,drive,(center_coeff hs).2,(center_coeff hs).1,h2]
theorem sound_good {c : ℂ} (hs : c^2=1/3) : good c 0 := by
  have nz (x : Seg) : g c x≠0 := by
    unfold g; rw [hs];norm_num
    have h:=x.property
    have sr : ((x:ℝ)^2-2)≠0 := by nlinarith [sq_nonneg (x:ℝ),mul_nonneg h.1 (sub_nonneg.mpr h.2)]
    exact_mod_cast (show (1:ℝ)+(x:ℝ)^2-3≠0 by intro h;apply sr;linear_combination h)
  let v : S := ⟨fun x=>(den c x)⁻¹, (den c).continuous.inv₀ (fun x=>den_val c x ▸ nz x)⟩
  have e : den c*v=1 := by ext x;change den c x*(den c x)⁻¹=1;rw [den_val];exact mul_inv_cancel₀ (nz x)
  refine ⟨⟨⟨den c,v,e,(mul_comm _ _).trans e⟩,rfl⟩,?_⟩
  have k : ((1:EndS)-iter c 0)=(1:EndS) := by
    rw [center_iter hs];ext X x;change X x-0=X x;exact sub_zero _
  exact k.symm ▸ (isUnit_one : IsUnit (1:EndS))


#print axioms radial_fixed
#print axioms sound_good
end AdS5CFT4.Gauge.BulkSound
