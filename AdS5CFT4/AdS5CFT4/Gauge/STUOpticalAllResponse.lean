import AdS5CFT4.Gauge.STUOpticalAllCombo
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter Finset Matrix AdS5CFT4.Moduli.STU
open STURCurrentMode
open scoped Topology BigOperators
def optSourceMatrix(src:Fin 3→CVec):Matrix (Fin 3) (Fin 3) ℂ:=fun i j=>src j i
theorem optSourceMatrix_mul(src:Fin 3→CVec)(c:CVec):optSourceMatrix src *ᵥ c=(fun i=>∑j:Fin 3,c j*src j i):=by
 funext i; change (∑j:Fin 3,src j i*c j)=_; apply Finset.sum_congr rfl;intro j _;ring
theorem opt_combo_sourcefree_zero{Q:Charge}{h:ℝ}{s:ℂ}(B:(j:Fin 3)→Ingoing Q h s (optUnit j))(c:CVec)
    (hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hs:0<s.re)
    (D:∀j:Fin 3,OpticalUVData (allCanonical (B j) hp qp temp))
    (H:(optComboUV B c hp qp temp D).src=0):c=0:=by
  let V:=optCombo B c
  let m:=allCanonical V hp qp temp
  let E:=optComboUV B c hp qp temp D
  have Z:=no_growth_at_work m hp qp temp hs (optical_uv_sourcefree_work E H) (ingoing_optical_work V hp qp temp hs)
  funext i
  have A(u:ℝ)(hu:u∈exterior):(ingoingEF V hp qp temp).a u i=0:=by
    have T:multiplier Q h s u*(ingoingEF V hp qp temp).a u i=0:=(Z u hu i).1
    exact (mul_eq_zero.mp T).resolve_left (multiplier_nonzero Q h s u)
  have L:=ingoing_horizon_a V hp qp temp i
  have Eq:∀ᶠ u in 𝓝[<] (1:ℝ),(ingoingEF V hp qp temp).a u i=0:=by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num:(0:ℝ)<1)] with u hu
    exact A u hu
  exact tendsto_nhds_unique_of_eventuallyEq L tendsto_const_nhds Eq
theorem opt_source_matrix_nonzero{Q:Charge}{h:ℝ}{s:ℂ}(B:(j:Fin 3)→Ingoing Q h s (optUnit j))
    (hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)(hs:0<s.re)
    (D:∀j:Fin 3,OpticalUVData (allCanonical (B j) hp qp temp)):
    (optSourceMatrix (fun j=>(D j).src)).det≠0:=by
  intro H
  obtain ⟨c,cn,V⟩:=(Matrix.exists_mulVec_eq_zero_iff).mpr H
  apply cn
  apply opt_combo_sourcefree_zero B c hp qp temp hs D
  rw [optSourceMatrix_mul] at V;exact V
theorem actual_all_frequency_optical_bvp{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re):
    ∃A B:Matrix (Fin 3) (Fin 3) ℂ,A.det≠0∧∀j:CVec,
      ∃c:CVec,∃U:Ingoing Q h s c,∃D:OpticalUVData (allCanonical U hp qp temp),
        D.src=j∧D.resp=B *ᵥ (A⁻¹ *ᵥ j)∧∀i:Fin 3,
          Tendsto (fun u=>(ingoingEF U hp qp temp).a u i) (𝓝[>] (0:ℝ)) (𝓝 (j i)):=by
  classical
  let V(i:Fin 3):Ingoing Q h s (optUnit i):=(actual_optical_global_ingoing hp qp temp hs (optUnit i)).some
  let D(i:Fin 3):OpticalUVData (allCanonical (V i) hp qp temp):=(actual_optical_uv_data (allCanonical (V i) hp qp temp) hp qp temp).some
  let A:=optSourceMatrix (fun i=>(D i).src)
  let B:=optSourceMatrix (fun i=>(D i).resp)
  have H:A.det≠0:=opt_source_matrix_nonzero V hp qp temp hs D
  refine ⟨A,B,H,?_⟩
  intro j
  let c:=A⁻¹ *ᵥ j
  have C:A *ᵥ c=j:=by unfold c;rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr H),one_mulVec]
  let U:=optCombo V c
  let R:=optComboUV V c hp qp temp D
  have S:R.src=j:=(optSourceMatrix_mul (fun i=>(D i).src) c).symm.trans C
  have E:R.resp=B *ᵥ (A⁻¹ *ᵥ j):=(optSourceMatrix_mul (fun i=>(D i).resp) c).symm
  refine ⟨c,U,R,S,E,?_⟩
  intro i
  have L:=optical_actual_ef_source (ingoingEF U hp qp temp) hp qp temp R i
  rwa [S] at L
#print axioms opt_source_matrix_nonzero
#print axioms actual_all_frequency_optical_bvp
end AdS5CFT4.Gauge.STUOpticalAll
