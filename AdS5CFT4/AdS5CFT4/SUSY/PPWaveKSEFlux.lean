import AdS5CFT4.SUSY.PPWaveKSEConnection
/-! Actual interior contraction of oriented source F5 into
the RR four-gamma term. BFHP (8) uses i/24 times rescaled
source F; the 24 orderings give the ordered four-products.
The two oriented volumes are actual measured Clifford words. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.PlaneWave
open Matrix BigOperators Dyon
def restTriple(f:Fin 4→M32)(i:Fin 4):M32:=
 ![f 1*f 2*f 3,-(f 0*f 2*f 3),f 0*f 1*f 3,-(f 0*f 1*f 2)] i
lemma restRead(f:Fin 4→M32)(sq:∀i,f i*f i=1)(anti:∀i j,i≠j→f i*f j= -(f j*f i))(i:Fin 4):
 f i*((f 0*f 1)*(f 2*f 3))=restTriple f i:=by
 fin_cases i
 · change f 0*((f 0*f 1)*(f 2*f 3))=f 1*f 2*f 3
   rw [show f 0*((f 0*f 1)*(f 2*f 3))=((f 0*f 0)*f 1)*(f 2*f 3) by noncomm_ring,sq,one_mul];noncomm_ring
 · change f 1*((f 0*f 1)*(f 2*f 3))= -(f 0*f 2*f 3)
   calc
    _=(f 1*f 0)*f 1*(f 2*f 3):=by noncomm_ring
    _= -(f 0*(f 1*f 1)*f 2*f 3):=by rw [anti 1 0 (by decide)];noncomm_ring
    _=_:=by rw [sq,mul_one]
 · change f 2*((f 0*f 1)*(f 2*f 3))=f 0*f 1*f 3
   calc
    _=(f 2*f 0)*f 1*f 2*f 3:=by noncomm_ring
    _= -(f 0*(f 2*f 1)*f 2*f 3):=by rw [anti 2 0 (by decide)];noncomm_ring
    _=f 0*f 1*(f 2*f 2)*f 3:=by rw [anti 2 1 (by decide)];noncomm_ring
    _=_:=by rw [sq,mul_one]
 · change f 3*((f 0*f 1)*(f 2*f 3))= -(f 0*f 1*f 2)
   calc
    _=(f 3*f 0)*f 1*f 2*f 3:=by noncomm_ring
    _= -(f 0*(f 3*f 1)*f 2*f 3):=by rw [anti 3 0 (by decide)];noncomm_ring
    _=f 0*f 1*(f 3*f 2)*f 3:=by rw [anti 3 1 (by decide)];noncomm_ring
    _= -(f 0*f 1*f 2*(f 3*f 3)):=by rw [anti 3 2 (by decide)];noncomm_ring
    _=_:=by rw [sq,mul_one]
def orientedRest(i:Trans):M32:=Sum.elim (restTriple (Tr∘Sum.inl)) (restTriple (Tr∘Sum.inr)) i
lemma measured_rest(i:Trans):orientedRest i=Tr i*V i:=by
 rcases i with i|i
 · change restTriple (Tr∘Sum.inl) i=Tr (Sum.inl i)*Avol
   rw [A_actual]
   exact (restRead _ (fun j=>Tr_sq _) (fun j k h=>Tr_anti _ _ (fun E=>h (Sum.inl.inj E))) i).symm
 · change restTriple (Tr∘Sum.inr) i=Tr (Sum.inr i)*Svol
   rw [S_actual]
   exact (restRead _ (fun j=>Tr_sq _) (fun j k h=>Tr_anti _ _ (fun E=>h (Sum.inr.inj E))) i).symm
def sourceFluxU(lam:ℝ):M32:=(lam:ℂ) • ((Tr (Sum.inl 0)*Tr (Sum.inl 1))*(Tr (Sum.inl 2)*Tr (Sum.inl 3))+
    (Tr (Sum.inr 0)*Tr (Sum.inr 1))*(Tr (Sum.inr 2)*Tr (Sum.inr 3)))
def sourceFluxI(lam:ℝ)(i:Trans):M32:=(-lam:ℂ) • (Lplus*orientedRest i)
theorem actual_FluxU(lam:ℝ):Complex.I • sourceFluxU lam=U lam:=by
 rw [sourceFluxU,←A_actual,←S_actual,smul_smul,U,totalVol]
theorem actual_FluxI(lam:ℝ)(i:Trans):Complex.I • sourceFluxI lam i=A lam i:=by
 rw [sourceFluxI,measured_rest,←mul_assoc]
 rfl
/-- Standard project physical gs F coefficient =4μ.
The source Eq.8 uses one eighth of this (Eq.8 before
rescaling). Metric scale μ² =4λ² in source coordinates. -/
theorem flux_normalization(μ:ℝ):(4*μ)/8=μ/2∧4*(μ/2)^2=μ^2:=by constructor <;>ring
#print axioms measured_rest
#print axioms actual_FluxU
#print axioms actual_FluxI
#print axioms flux_normalization
end AdS5CFT4.SUSY.IIBSpin.PlaneWave
