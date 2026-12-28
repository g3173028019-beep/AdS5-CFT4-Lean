import AdS5CFT4.Perturbative.MHVSoftKinematics
import Mathlib.Logic.Equiv.Fin.Rotate

/-! The actual cyclic Parke–Taylor denominator under
holomorphic soft insertion. The original last-to-zero
hard bracket is replaced by its two soft brackets,
each exactly linear in ε, while every other actual
adjacent bracket is unchanged. Combined with the
independent recoil/Grassmann lift, this proves the
exact selected tree super-MHV inverse-soft identity
on the regular nonzero-bracket patch. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MHVSoft
open Finset AdS5CFT4.SUSY AdS5CFT4.Perturbative.Dual

theorem rot_castSucc {n:ℕ}(i:Fin n):
    finRotate (n+1) i.castSucc=i.succ:=by
  apply Fin.ext
  rw [coe_finRotate]
  have H:i.castSucc≠Fin.last n:=by
    intro E
    have C:=congrArg Fin.val E
    change i.val=n at C
    omega
  rw [if_neg H]
  rfl

theorem rot_last (n:ℕ):finRotate (n+1) (Fin.last n)=0:=by
  apply Fin.ext
  rw [coe_finRotate]
  simp

def cyclicDenom {n:ℕ}(u:Fin n→Weyl):ℂ:=
  ∏i:Fin n,angle (u i) (u (finRotate n i))
def openChain {n:ℕ}(u:Fin (n+1)→Weyl):ℂ:=
  ∏i:Fin n,angle (u i.castSucc) (u i.succ)

theorem cyclic_hard {n:ℕ}(u:Fin (n+1)→Weyl):
    cyclicDenom u=openChain u*angle (u (Fin.last n)) (u 0):=by
  unfold cyclicDenom openChain
  rw [Fin.prod_univ_castSucc]
  simp only [rot_castSucc,rot_last]

theorem angle_softL (u s:Weyl)(ε:ℂ):
    angle u (softSpinor ε s)=ε*angle u s:=by unfold angle softSpinor;ring
theorem angle_softR (u s:Weyl)(ε:ℂ):
    angle (softSpinor ε s) u=ε*angle s u:=by unfold angle softSpinor;ring

theorem castSucc_succ {n:ℕ}(i:Fin n):i.castSucc.succ=i.succ.castSucc:=Fin.ext rfl

theorem actual_soft_cyclic {n:ℕ}(u:Fin (n+1)→Weyl)(s:Weyl)(ε:ℂ):
    cyclicDenom (softU u s ε)=
      openChain u*(ε^2*angle (u (Fin.last n)) s*angle s (u 0)):=by
  rw [cyclic_hard]
  unfold openChain
  rw [Fin.prod_univ_castSucc]
  simp only [softU_last,Fin.succ_last,angle_softL,angle_softR,
    show (0:Fin (n+1+1))=(0:Fin (n+1)).castSucc from rfl,softU_hard]
  simp only [castSucc_succ,softU_hard]
  ring

def amplitude {n:ℕ}(u:Fin n→Weyl):Ward.SuperPoly n:=
  (cyclicDenom u)⁻¹ • Ward.delta8 u

def softFactor(l r s:Weyl):ℂ:=angle l r/(angle l s*angle s r)

theorem exact_soft_MHV {n:ℕ}(u:Fin (n+1)→Weyl)(s:Weyl)(ε:ℂ)
    (H:angle (u (Fin.last n)) (u 0)≠0)(HA:angle (u (Fin.last n)) s≠0)
    (HB:angle s (u 0)≠0)(HD:openChain u≠0)(E:ε≠0):
    ε^2 • amplitude (softU u s ε)=
      softFactor (u (Fin.last n)) (u 0) s •
        ExteriorAlgebra.map (liftEta u s (Fin.last n) 0 ε) (amplitude u):=by
  unfold amplitude
  rw [map_smul,actual_soft_delta8 u s (Fin.last n) 0 H ε,smul_smul,smul_smul,
    actual_soft_cyclic,cyclic_hard]
  congr 1
  unfold softFactor
  field_simp [H,HA,HB,HD,E]
  <;>ring

#print axioms actual_soft_cyclic
#print axioms exact_soft_MHV
end AdS5CFT4.Perturbative.MHVSoft
