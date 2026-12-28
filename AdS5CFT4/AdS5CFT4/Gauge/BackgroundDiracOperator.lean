import AdS5CFT4.Gauge.SmoothSpacetime
import AdS5CFT4.Gauge.BackgroundSpinTrace
/-! Genuine smooth adjoint-valued Dirac differential operator in an arbitrary
4d gauge background. Its square is reduced by commuting coordinate and
constant spin operations; no background field equation is needed. -/
noncomputable section
namespace AdS5CFT4.Gauge.Background
open Matrix AdS5CFT4.SUSY.SchurKK
variable {N:ℕ}
abbrev Spinor (N:ℕ):=Spin→Colour N Smooth
def spinAct (M:Mat)(ψ:Spinor N):Spinor N:=fun a=>∑b,(algebraMap ℂ Smooth (M a b)) • ψ b
def dcov (B:Connection N Smooth)(μ:Space)(ψ:Spinor N):Spinor N:=fun a=>cov continuum B μ (ψ a)
theorem cov_sum (B:Connection N Smooth)(μ:Space){ι:Type*}[Fintype ι](X:ι→Colour N Smooth):
    cov continuum B μ (∑i,X i)=∑i,cov continuum B μ (X i):=by
  simp [cov,bracket,Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
theorem cov_const (B:Connection N Smooth)(μ:Space)(c:ℂ)(X:Colour N Smooth):
    cov continuum B μ ((algebraMap ℂ Smooth c) • X)= (algebraMap ℂ Smooth c) • cov continuum B μ X:=by
  have E:entryD continuum μ ((algebraMap ℂ Smooth c) • X)= (algebraMap ℂ Smooth c) • entryD continuum μ X:=by
    apply Matrix.ext;intro i j
    change continuum.partialD μ ((algebraMap ℂ Smooth c)*(X i j))=(algebraMap ℂ Smooth c)*continuum.partialD μ (X i j)
    rw [continuum.leibniz,d_constant,zero_mul,zero_add]
  simp only [cov,bracket,E,Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_sub]
theorem cov_spin (B:Connection N Smooth)(μ:Space)(M:Mat)(ψ:Spinor N):
    dcov B μ (spinAct M ψ)=spinAct M (dcov B μ ψ):=by
  funext a
  simp only [dcov,spinAct,cov_sum,cov_const]
theorem spin_mul (M K:Mat)(ψ:Spinor N):spinAct M (spinAct K ψ)=spinAct (M*K) ψ:=by
  funext a
  simp only [spinAct,Matrix.mul_apply,map_sum,Finset.sum_smul,Finset.smul_sum,smul_smul,map_mul]
  rw [Finset.sum_comm]
theorem spin_add (M K:Mat)(ψ:Spinor N):spinAct (M+K) ψ=spinAct M ψ+spinAct K ψ:=by
  funext a
  simp [spinAct,Matrix.add_apply,map_add,add_smul,Finset.sum_add_distrib]
theorem spin_one (ψ:Spinor N):spinAct 1 ψ=ψ:=by
  funext a
  simp [spinAct,Matrix.one_apply,apply_ite]
def dirac(B:Connection N Smooth)(ψ:Spinor N):Spinor N:=∑i:V,spinAct (g i) (dcov B i ψ)
theorem actual_dirac_square(B:Connection N Smooth)(ψ:Spinor N):
    dirac B (dirac B ψ)= ∑i:V,∑j:V,spinAct (g i*g j) (dcov B i (dcov B j ψ)):=by
  funext a
  unfold dirac
  simp only [spinAct,dcov,Finset.sum_apply,cov_sum,cov_const,Matrix.mul_apply,map_sum,map_mul,Finset.sum_smul,
    Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl;intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro j _
  rw [Finset.sum_comm]

theorem actual_commutator(B:Connection N Smooth)(ψ:Spinor N)(i j:V):
    dcov B i (dcov B j ψ)-dcov B j (dcov B i ψ)=fun s=>bracket (curv continuum B i j) (ψ s):=by
  funext s;exact curvature_on_adjoint continuum B i j (ψ s)
#print axioms actual_dirac_square
#print axioms actual_commutator
end AdS5CFT4.Gauge.Background
