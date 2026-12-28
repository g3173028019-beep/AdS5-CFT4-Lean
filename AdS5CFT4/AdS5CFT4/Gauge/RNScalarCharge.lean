import AdS5CFT4.Gauge.RNScalarBasis
/-! Exact matrix exponential gauge-kinetic congruence and the
canonical covariant kinetic trace of the selected charge-two
plane, independently from its actual finite basis. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNScalar
open Matrix NormedSpace
open scoped Matrix.Norms.Operator
def Ju:M6ˣ:=⟨J,-J,by rw [mul_neg,complex_structure,neg_neg],by rw [neg_mul,complex_structure,neg_neg]⟩
theorem inverse_gauge_unchanged {X:M6} (anti:J*X= -(X*J)):
    exp (-X)*J*exp (-X)=J:=by
  have E:J*(-X)*(-J)=X:=by
    calc J*(-X)*(-J)=J*X*J:=by noncomm_ring
         _=-(X*J)*J:=by rw [anti]
         _=-(X*(J*J)):=by noncomm_ring
         _=X:=by rw [complex_structure,mul_neg,mul_one,neg_neg]
  have H:=Matrix.exp_units_conj Ju (-X)
  change exp (J*(-X)*(-J))=J*exp (-X)*(-J) at H
  rw [E] at H
  have A:exp X*J=J*exp (-X):=by
    rw [H,Matrix.mul_assoc,neg_mul,complex_structure,neg_neg,mul_one]
  have C:Commute (-X) X:=by unfold Commute SemiconjBy;rw [neg_mul,mul_neg]
  have D:exp (-X)*exp X=1:=by rw [←Matrix.exp_add_of_commute (-X) X C,neg_add_cancel,NormedSpace.exp_zero]
  calc exp (-X)*J*exp (-X)=exp (-X)*(J*exp (-X)):=by rw [Matrix.mul_assoc]
       _=exp (-X)*(exp X*J):=by rw [←A]
       _=J:=by rw [←Matrix.mul_assoc,D,one_mul]
def gaugeBilinear (X F G:M6):ℂ:= -((exp (-X)*F*exp (-X))*G).trace
theorem actual_background_kinetic (s t a:ℂ) (G:M6):
    gaugeBilinear (mode s t) (a • J) G= -(a • J*G).trace:=by
  unfold gaugeBilinear
  rw [mul_smul_comm,smul_mul_assoc,inverse_gauge_unchanged (mode_anti s t)]
def indexedGauge (U F G:M6):ℂ:=
  ∑k:Fin 6,∑l:Fin 6,(∑j:Fin 6,∑i:Fin 6,U i k*U j l*F i j)*G k l
theorem indexed_trace (U F G:M6) (SU:Uᵀ=U) (AG:Gᵀ= -G):
    indexedGauge U F G= -((U*F*U)*G).trace:=by
  have hU(i k:Fin 6):U i k=U k i:=by
    have E:=congrArg (fun X:M6=>X k i) SU
    exact E
  have hG(k l:Fin 6):G l k= -G k l:=by
    have E:=congrArg (fun X:M6=>X k l) AG
    exact E
  have E(k l:Fin 6):(∑j:Fin 6,∑i:Fin 6,U i k*U j l*F i j)=(U*F*U) k l:=by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Matrix.mul_apply,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hU i k]
    ring
  unfold indexedGauge
  simp_rw [E]
  -- Treat the outer product as a matrix to avoid expanding its interior.
  let A:=U*F*U
  rw [show ((U*F*U)*G).trace=∑k:Fin 6,∑l:Fin 6,A k l*G l k by
    unfold Matrix.trace;apply Finset.sum_congr rfl;intro k hk;exact Matrix.mul_apply]
  change (∑k:Fin 6,∑l:Fin 6,A k l*G k l)= -(∑k:Fin 6,∑l:Fin 6,A k l*G l k)
  have H:(∑k:Fin 6,∑l:Fin 6,A k l*G l k)= -(∑k:Fin 6,∑l:Fin 6,A k l*G k l):=by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    rw [hG k l,mul_neg]
  rw [H,neg_neg]
theorem actual_indexed_gauge (s t a:ℂ) (G:M6) (AG:Gᵀ= -G):
    indexedGauge (exp (-mode s t)) (a • J) G= -(a • J*G).trace:=by
  have SU:(exp (-mode s t))ᵀ=exp (-mode s t):=by
    rw [←Matrix.exp_transpose,Matrix.transpose_neg,mode_symmetric]
  rw [indexed_trace _ _ G SU AG]
  exact actual_background_kinetic s t a G
#print axioms actual_indexed_gauge
/-- The canonical covariant derivative for the selected two real
polarizations, written as an actual matrix. For Z=s+i t the
complex derivative is dZ−2i A Z. -/
def covMode (A s t ds dt:ℂ):M6:=mode ds dt+A • (J*mode s t-mode s t*J)
theorem covMode_readout (A s t ds dt:ℂ):
    covMode A s t ds dt=mode (ds+2*A*t) (dt-2*A*s):=by
  unfold covMode
  rw [true_mode_charge]
  unfold mode
  module
theorem complex_covariant (A s t ds dt:ℝ):
    ((ds+2*A*t:ℝ):ℂ)+Complex.I*((dt-2*A*s:ℝ):ℂ)=
      (ds:ℂ)+Complex.I*dt-2*Complex.I*A*((s:ℂ)+Complex.I*t):=by
  push_cast
  linear_combination 2*(A:ℂ)*(t:ℂ)*Complex.I_sq
theorem kinetic_trace (A s t ds dt:ℂ):((covMode A s t ds dt)^2).trace/4=
    ((ds+2*A*t)^2+(dt-2*A*s)^2)/2:=by
  rw [covMode_readout,mode_square_trace]
  ring
#print axioms true_mode_charge
#print axioms inverse_gauge_unchanged
#print axioms actual_background_kinetic
#print axioms kinetic_trace
end AdS5CFT4.Gauge.RNScalar

