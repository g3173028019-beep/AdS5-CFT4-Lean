import AdS5CFT4.SUSY.CompactMixedRelationCreators
/-! Actual finite-color commuting scalar evaluation into the
original exterior algebra, followed by a diagonal two-direction
exterior linear map. No independence of color traces is assumed. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false

def evalOcc{N:ℕ}(z:Color N→ℂ)(t:Occ N):ℂ:=∏p:Color N,z p^(t p)
lemma evalOcc_zero{N:ℕ}(z:Color N→ℂ):evalOcc z 0=1:=by simp [evalOcc]
lemma evalOcc_up{N:ℕ}(z:Color N→ℂ)(p:Color N)(t:Occ N):
    evalOcc z (up p t)=z p*evalOcc z t:=by
  unfold evalOcc
  rw [Fintype.prod_eq_mul_prod_compl p,Fintype.prod_eq_mul_prod_compl p]
  have E:(∏i∈({p}ᶜ:Finset (Color N)),z i^((up p t) i))=
      ∏i∈({p}ᶜ:Finset (Color N)),z i^(t i):=by
    apply Finset.prod_congr rfl
    intro i hi
    have A:p≠i:=by simpa [eq_comm] using hi
    rw [up_read,if_neg A,add_zero]
  rw [E,up_read]
  simp [pow_succ]
  ring

def evalColor{N:ℕ}(z:Color N→ℂ):Mix N→ₗ[ℂ]F N:=
  Finsupp.lsum ℂ (fun t=>evalOcc z t • LinearMap.id)
lemma evalColor_single{N:ℕ}(z:Color N→ℂ)(t:Occ N)(u:F N):
    evalColor z (Finsupp.single t u)=evalOcc z t • u:=by rw [evalColor,Finsupp.lsum_single];rfl

theorem evalColor_BC{N:ℕ}(z:Color N→ℂ)(p:Color N)(v:Mix N):
    evalColor z (BC p v)=z p • evalColor z v:=by
  have H:(evalColor z).comp (BC p)=z p • evalColor z:=by
    apply Finsupp.lhom_ext
    intro t u
    change evalColor z (BC p (Finsupp.single t u))=z p • evalColor z (Finsupp.single t u)
    rw [BC_single,evalColor_single,evalColor_single,evalOcc_up,smul_smul]
  exact LinearMap.congr_fun H v
theorem evalColor_FC{N:ℕ}(z:Color N→ℂ)(p:Color N)(v:Mix N):
    evalColor z (FC p v)=DerivativeFermion.χ (mode p)*evalColor z v:=by
  have H:(evalColor z).comp (FC p)=
      (LinearMap.mulLeft ℂ (DerivativeFermion.χ (mode p))).comp (evalColor z):=by
    apply Finsupp.lhom_ext
    intro t u
    change evalColor z (FC p (Finsupp.single t u))=
      DerivativeFermion.χ (mode p)*evalColor z (Finsupp.single t u)
    rw [FC_single,evalColor_single,evalColor_single]
    change evalOcc z t • (DerivativeFermion.χ (mode p)*u)=_
    rw [mul_smul_comm]
  exact LinearMap.congr_fun H v

def scalarDiagonal{N:ℕ}(a b:Fin N)(p:Color N):ℂ:=
  if p.1=p.2 then (if p.1=a then 1 else 0)-(if p.1=b then 1 else 0) else 0

abbrev CartanOdd:=ExteriorAlgebra ℂ (Fin 2→ℂ)
def pickDiag{N:ℕ}(a b:Fin N)(i:Fin 2):Color N:=if i=0 then (a,a) else (b,b)
def readDiag{N:ℕ}(a b:Fin N):DerivativeFermion.Vec 1 N→ₗ[ℂ](Fin 2→ℂ) where
  toFun u i:=u (mode (pickDiag a b i))
  map_add' u v:=rfl
  map_smul' c u:=rfl

def χdiag{N:ℕ}(a b:Fin N)(p:Color N):CartanOdd:=
  ExteriorAlgebra.ι ℂ (readDiag a b (DerivativeFermion.basis (mode p)))

def cartanMarker{N:ℕ}(a b:Fin N):Mix N→ₗ[ℂ]CartanOdd:=
  (ExteriorAlgebra.map (readDiag a b)).toLinearMap.comp (evalColor (scalarDiagonal a b))

theorem marker_BC{N:ℕ}(a b:Fin N)(p:Color N)(v:Mix N):
    cartanMarker a b (BC p v)=scalarDiagonal a b p • cartanMarker a b v:=by
  unfold cartanMarker
  rw [LinearMap.comp_apply,LinearMap.comp_apply,evalColor_BC,map_smul]
theorem marker_FC{N:ℕ}(a b:Fin N)(p:Color N)(v:Mix N):
    cartanMarker a b (FC p v)=χdiag a b p*cartanMarker a b v:=by
  unfold cartanMarker
  rw [LinearMap.comp_apply,LinearMap.comp_apply,evalColor_FC]
  change ExteriorAlgebra.map (readDiag a b) (DerivativeFermion.χ (mode p)*_)=_
  rw [map_mul]
  simp [χdiag,DerivativeFermion.χ]

lemma marker_vac{N:ℕ}(a b:Fin N):cartanMarker a b (noZ 1)=1:=by
  unfold cartanMarker noZ
  rw [LinearMap.comp_apply,Finsupp.lsingle_apply,evalColor_single,evalOcc_zero,one_smul]
  exact map_one (ExteriorAlgebra.map (readDiag a b))

lemma χdiag_off{N:ℕ}(a b i j:Fin N)(h:i≠j):χdiag a b (i,j)=0:=by
  have E:readDiag a b (DerivativeFermion.basis (mode (i,j)))=0:=by
    funext r
    fin_cases r <;>simp [readDiag,pickDiag,DerivativeFermion.basis,mode,Pi.single_apply,Prod.mk.injEq] <;>grind
  rw [χdiag,E,map_zero]

def χmark(i:Fin 2):CartanOdd:=ExteriorAlgebra.ι ℂ (Pi.single i 1)

lemma χdiag_a{N:ℕ}(a b:Fin N)(h:a≠b):χdiag a b (a,a)=χmark 0:=by
  unfold χdiag χmark
  congr 1
  funext r
  fin_cases r <;>simp [readDiag,pickDiag,DerivativeFermion.basis,mode,Pi.single_apply,h,h.symm]
lemma χdiag_b{N:ℕ}(a b:Fin N)(h:a≠b):χdiag a b (b,b)=χmark 1:=by
  unfold χdiag χmark
  congr 1
  funext r
  fin_cases r <;>simp [readDiag,pickDiag,DerivativeFermion.basis,mode,Pi.single_apply,h,h.symm]
lemma χdiag_other{N:ℕ}(a b i:Fin N)(ha:i≠a)(hb:i≠b):χdiag a b (i,i)=0:=by
  have H:readDiag a b (DerivativeFermion.basis (mode (i,i)))=0:=by
    funext r
    fin_cases r <;>simp [readDiag,pickDiag,DerivativeFermion.basis,mode,Pi.single_apply,ha,hb,ha.symm,hb.symm]
  rw [χdiag,H,map_zero]

#print axioms evalColor_BC
#print axioms evalColor_FC
#print axioms marker_BC
#print axioms marker_FC
#print axioms χdiag_off
end AdS5CFT4.SUSY.CompactMixed
