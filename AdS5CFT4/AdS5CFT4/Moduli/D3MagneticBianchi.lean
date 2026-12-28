import AdS5CFT4.Moduli.D3MulticenterHarmonic
import AdS5CFT4.Moduli.D3RRBianchi
import Mathlib.LinearAlgebra.Determinant

/-! d(i_V vol₆) = (div V) vol₆ by the actual exterior derivative
on the Cartesian transverse chart. This is the magnetic D3 Bianchi
identity (the minus sign in the physical RR form is kept). -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi
open Matrix Filter Set
open scoped Topology BigOperators
set_option maxRecDepth 5000
abbrev C6:=Fin 6→ℝ
def basis6:=Pi.basisFun ℝ (Fin 6)
def chartVolume (n:ℕ) : (Fin n→ℝ) [⋀^Fin n]→L[ℝ] ℝ :=
  { (Matrix.detRowAlternating : (Fin n→ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ) with
    cont:=by change Continuous (fun m:Matrix (Fin n) (Fin n) ℝ↦m.det); fun_prop }
theorem chartVolume_apply (n:ℕ) (v:Fin n→Fin n→ℝ) : chartVolume n v=(Matrix.of v).det := rfl
abbrev vol6 := chartVolume 6
def magForm (V:C6→C6) (y:C6):C6 [⋀^Fin 5]→L[ℝ] ℝ := -(vol6.curryLeft (V y))

theorem update_det (i:Fin 6) (v:C6) : vol6 (Function.update basis6 i v)=v i := by
  have rwB : (fun i:Fin 6↦basis6 i)=(1:Matrix (Fin 6) (Fin 6) ℝ) := by
    funext j k; simp [basis6,Pi.single_apply,Matrix.one_apply,eq_comm]
  rw [chartVolume_apply]; change (Matrix.of (Function.update (fun k↦basis6 k) i v)).det=_
  rw [rwB]; change ((1:Matrix (Fin 6) (Fin 6) ℝ).updateRow i v).det=_
  have e : (∑k,v k • (1:Matrix (Fin 6) (Fin 6) ℝ) k)=v := by
    funext j; simp [Matrix.one_apply,Finset.sum_apply,Pi.smul_apply,mul_ite,smul_eq_mul]
  conv_lhs => rw [←e]
  rw [Matrix.det_updateRow_sum,Matrix.det_one,smul_eq_mul,mul_one]

theorem insert_eval (i:Fin 6) (v:C6) :
    vol6.curryLeft v (i.removeNth basis6)=(-1:ℝ)^i.val*v i := by
  rw [ContinuousAlternatingMap.curryLeft_apply_apply,←vol6.neg_one_pow_smul_map_insertNth,
    Fin.insertNth_removeNth,update_det]; simp

theorem d_magnetic (V:C6→C6) {y:C6} (h:DifferentiableAt ℝ V y) :
    extDeriv (magForm V) y basis6= -(∑i,fderiv ℝ (fun z↦V z i) y (basis6 i)) := by
  have hf:DifferentiableAt ℝ (magForm V) y := (vol6.curryLeft.differentiableAt.comp y h).neg
  rw [extDeriv_apply hf,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro i _
  have e:(fun z↦magForm V z (i.removeNth basis6))=fun z↦-((-1:ℝ)^i.val*V z i) := by
    funext z; change -(vol6.curryLeft (V z) (i.removeNth basis6))=_; rw [insert_eval]
  rw [e]; have hi:DifferentiableAt ℝ (fun z↦V z i) y := (differentiableAt_apply i (V y)).comp y h
  simp [fderiv_neg,fderiv_const_mul hi,Int.cast_pow,←mul_assoc,←mul_pow]

theorem dmag_closed (V:C6→C6) {y:C6} (h:DifferentiableAt ℝ V y)
    (tr:(∑i,fderiv ℝ (fun z↦V z i) y (basis6 i))=0) : extDeriv (magForm V) y=0 := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply (AlternatingMap.map_basis_eq_zero_iff basis6 _).mp
  change extDeriv (magForm V) y basis6=0
  rw [d_magnetic V h,tr,neg_zero]

def physGrad {K:ℕ} (P:Fin K→D3Transverse) (Q:Fin K→ℝ) (y:C6):C6 := grad P Q (WithLp.toLp 2 y)
theorem physGrad_diff {K:ℕ} (P:Fin K→D3Transverse) (Q:Fin K→ℝ) {y:C6}
    (reg:∀a,WithLp.toLp 2 y≠P a) : DifferentiableAt ℝ (physGrad P Q) y := by
  apply differentiableAt_pi.mpr; intro i
  change DifferentiableAt ℝ (fun y:C6↦∑a,-4*Q a*(y i-P a i)/(∑j,(y j-P a j)^2)^3) y
  have nz (a:Fin K) : (∑j,(y j-P a j)^2)≠0 := (transverseSq_pos (sub_ne_zero.mpr (reg a))).ne'
  apply DifferentiableAt.fun_sum; intro a _
  fun_prop (disch:=first | exact pow_ne_zero 3 (nz a) | exact nz a)

theorem physical_mag_closed {K:ℕ} (P:Fin K→D3Transverse) (Q:Fin K→ℝ) {y:C6}
    (reg:∀a,WithLp.toLp 2 y≠P a) : extDeriv (magForm (physGrad P Q)) y=0 := by
  have hd:=physGrad_diff P Q reg
  apply dmag_closed _ hd
  rw [←zero_hess_trace P Q (WithLp.toLp 2 y) reg]
  apply Finset.sum_congr rfl; intro i _
  have line : HasDerivAt (fun t:ℝ↦y+t • basis6 i) (basis6 i) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const (basis6 i)).const_add y)
  have di:DifferentiableAt ℝ (fun z↦physGrad P Q z i) y := (differentiableAt_apply i (physGrad P Q y)).comp y hd
  have f:=di.hasFDerivAt.comp_hasDerivAt_of_eq 0 line (by simp)
  have d:=d_grad P Q (WithLp.toLp 2 y) reg i i
  have path:(fun s:ℝ↦physGrad P Q (y+s • basis6 i) i)=fun s↦grad P Q (WithLp.toLp 2 y+s • transverseAxis i) i := by
    funext s; unfold physGrad; congr 2; ext j; simp [basis6,transverseAxis,Pi.single_apply,eq_comm]
  apply f.unique
  change HasDerivAt (fun t:ℝ↦physGrad P Q (y+t • basis6 i) i) _ 0
  rw [path]; exact d

#print axioms d_magnetic
#print axioms physical_mag_closed
end AdS5CFT4.Moduli.Multi
