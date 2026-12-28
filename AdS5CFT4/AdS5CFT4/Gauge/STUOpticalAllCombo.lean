import AdS5CFT4.Gauge.STUOpticalAllIngoing
import AdS5CFT4.Gauge.STUOpticalAllUVData
noncomputable section
namespace AdS5CFT4.Gauge.STUOpticalAll
open Real Complex Set Filter Finset AdS5CFT4.Moduli.STU
open STURCurrentMode
open scoped Topology BigOperators ComplexConjugate
def optUnit(i:Fin 3):CVec:=Pi.single i 1
def optHorSeedL(Q:Charge)(h:ℝ)(s:ℂ):CVec→ₗ[ℂ]OState where
  toFun:=optHorSeed Q h s
  map_add' a b:=by apply Prod.ext <;>funext i <;>simp [optHorSeed,Pi.add_apply] <;>ring
  map_smul' x a:=by apply Prod.ext <;>funext i <;>simp [optHorSeed,Pi.smul_apply,smul_eq_mul] <;>ring
def optCombo{Q:Charge}{h:ℝ}{s:ℂ}(B:(j:Fin 3)→Ingoing Q h s (optUnit j))(c:CVec):Ingoing Q h s c where
  state:=fun u=>∑j:Fin 3,c j • (B j).state u
  evolution:=by
    intro u hu
    have F:=HasDerivAt.fun_sum (u:=Finset.univ) (fun j _=>((B j).evolution u hu).const_smul (c j))
    apply F.congr_deriv
    change (∑j:Fin 3,c j • optEFOperator Q h s u ((B j).state u))=optEFOperator Q h s u (∑j:Fin 3,c j • (B j).state u)
    rw [map_sum];simp only [map_smul]
  horizon:=by
    have F:=tendsto_finsetSum (univ:Finset (Fin 3)) (fun j _=>(tendsto_const_nhds (x:=c j)).smul (B j).horizon)
    have E:(∑j:Fin 3,c j • optHorSeed Q h s (optUnit j))=optHorSeed Q h s c:=by
      change (∑j:Fin 3,c j • optHorSeedL Q h s (optUnit j))=optHorSeedL Q h s c
      simp only [←map_smul,←map_sum]
      congr 1;funext i
      simp [optUnit,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,eq_comm]
    rwa [E] at F
def allCanonical{Q:Charge}{h:ℝ}{s:ℂ}{c:CVec}(B:Ingoing Q h s c)(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h):Canonical Q h s:=canonical (ingoingEF B hp qp temp) hp qp temp
theorem opt_combo_canonical{Q:Charge}{h:ℝ}{s:ℂ}(B:(j:Fin 3)→Ingoing Q h s (optUnit j))(c:CVec)
    (hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)
    {u:ℝ}(hu:u∈exterior)(i:Fin 3):
    (allCanonical (optCombo B c) hp qp temp).U u i=∑j:Fin 3,c j*(allCanonical (B j) hp qp temp).U u i∧
    (allCanonical (optCombo B c) hp qp temp).J u i=∑j:Fin 3,c j*(allCanonical (B j) hp qp temp).J u i:=by
  have F:((optCombo B c).state u).1 i=∑j:Fin 3,c j*((B j).state u).1 i:=by
    simp [optCombo,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Prod.fst_sum]
  have G:((optCombo B c).state u).2 i=∑j:Fin 3,c j*((B j).state u).2 i:=by
    simp [optCombo,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Prod.snd_sum]
  have P{c':CVec}(V:Ingoing Q h s c'):
      efMomentum Q h s (ingoingEF V hp qp temp).a (ingoingEF V hp qp temp).da u i=(V.state u).2 i:=
    opt_momentum_read hp qp temp hu s (V.state u) i
  constructor
  · change multiplier Q h s u*((optCombo B c).state u).1 i=∑j:Fin 3,c j*(multiplier Q h s u*((B j).state u).1 i)
    rw [F,Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
  · change multiplier Q h s u*efMomentum Q h s (ingoingEF (optCombo B c) hp qp temp).a (ingoingEF (optCombo B c) hp qp temp).da u i=
      ∑j:Fin 3,c j*(multiplier Q h s u*efMomentum Q h s (ingoingEF (B j) hp qp temp).a (ingoingEF (B j) hp qp temp).da u i)
    simp_rw [P]
    rw [G,Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
def optComboUV{Q:Charge}{h:ℝ}{s:ℂ}(B:(j:Fin 3)→Ingoing Q h s (optUnit j))(c:CVec)
    (hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)
    (D:∀j:Fin 3,OpticalUVData (allCanonical (B j) hp qp temp)):
    OpticalUVData (allCanonical (optCombo B c) hp qp temp) where
  src:=fun i=>∑j:Fin 3,c j*(D j).src i
  resp:=fun i=>∑j:Fin 3,c j*(D j).resp i
  sourceLimit:=by
    intro i
    have T:=tendsto_finsetSum (univ:Finset (Fin 3)) (fun j _=>(D j).sourceLimit i |>.const_mul (c j))
    apply T.congr'
    filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with u hu
    exact (opt_combo_canonical B c hp qp temp hu i).1.symm
  momentumLimit:=by
    intro i
    have T:=tendsto_finsetSum (univ:Finset (Fin 3)) (fun j _=>(D j).momentumLimit i |>.const_mul (c j))
    apply T.congr'
    filter_upwards [Ioo_mem_nhdsGT (by norm_num:(0:ℝ)<1)] with u hu
    change (∑j:Fin 3,c j*((allCanonical (B j) hp qp temp).J u i-Real.log u • (s^2*(D j).src i)))=
      (allCanonical (optCombo B c) hp qp temp).J u i-Real.log u • (s^2*∑j:Fin 3,c j*(D j).src i)
    rw [(opt_combo_canonical B c hp qp temp hu i).2]
    simp only [Complex.real_smul,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1;apply Finset.sum_congr rfl;intro j _;ring
#print axioms optCombo
#print axioms opt_combo_canonical
#print axioms optComboUV
end AdS5CFT4.Gauge.STUOpticalAll
