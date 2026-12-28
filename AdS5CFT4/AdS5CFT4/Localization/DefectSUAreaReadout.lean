import AdS5CFT4.Localization.DefectSUAreaComponent
import AdS5CFT4.Localization.DefectUAreaGram
/-! Exact SU(N) area source as a positive finite mixture of actual
lower-rank trace-free Cartan measurements convolved with independent
Gaussian noise. This avoids presuming center deconvolution preserves
positivity. The selected physical area localization input is kept. -/
noncomputable section
open Real Finset Polynomial MeasureTheory ProbabilityTheory Set
namespace AdS5CFT4.Localization.DefectSUArea
open AdS5CFT4.Localization DefectFiniteLoop DefectTopFunctional

local instance (N:ℕ):IsFiniteMeasure (weylMeasure N):=areaWeyl_finite N

def pref(n m:ℕ)(z:ℝ):ℝ:=D (n-m) z/(associatedAtNeg (n+1) z*partition (m+1))
def mix(n:ℕ)(z t:ℝ):ℝ:=∑m∈range (n+1),pref n m z*∑j:Fin (m+1),mgf (component n m z j) (prodLaw m) t
def areaSource(n:ℕ)(z t:ℝ):ℝ:=W (n+1) 0 (z*(1+t^2))/W (n+1) 0 z

theorem pref_pos(n m:ℕ){z:ℝ}(Z:0<z):0<pref n m z:=by
  unfold pref
  exact div_pos (delta_pos _ Z) (mul_pos (assoc_positive (by omega) Z.le) (partition_pos _))

theorem mix_exact(n:ℕ){z:ℝ}(Z:0<z)(t:ℝ):
    mix n z t=areaSource n z t:=by
  unfold mix
  have P:0<associatedAtNeg (n+1) z:=assoc_positive (by omega) Z.le
  have E(m:ℕ)(M:m∈range (n+1)):pref n m z*(∑j:Fin (m+1),mgf (component n m z j) (prodLaw m) t)=
      exp (c (n+1)*z*t^2)*(associatedAtNeg (m+1) (z*t^2)*D (n-m) z)/associatedAtNeg (n+1) z:=by
    have H:=component_sum n m Z.le (mem_range_succ_iff.mp M) t
    unfold pref
    rw [show D (n-m) z/(associatedAtNeg (n+1) z*partition (m+1))*(∑j:Fin (m+1),mgf (component n m z j) (prodLaw m) t)=
        D (n-m) z/associatedAtNeg (n+1) z*((∑j:Fin (m+1),mgf (component n m z j) (prodLaw m) t)/partition (m+1)) by ring,H]
    ring
  rw [show (∑m∈range (n+1),pref n m z*(∑j:Fin (m+1),mgf (component n m z j) (prodLaw m) t))=
      ∑m∈range (n+1),exp (c (n+1)*z*t^2)*(associatedAtNeg (m+1) (z*t^2)*D (n-m) z)/associatedAtNeg (n+1) z by apply sum_congr rfl;exact E,
      ←sum_div,←mul_sum,←assoc_split]
  unfold areaSource W
  simp only [DefectFiniteLoop.D,DefectFiniteLoop.P_eval]
  rw [show c (n+1)*(z*(1+t^2))=c (n+1)*z+c (n+1)*z*t^2 by ring,exp_add,
      show z*(1+t^2)=z*t^2+z by ring]
  field_simp [P.ne',exp_ne_zero,show ((n+1:ℕ):ℝ)≠0 by exact_mod_cast Nat.succ_ne_zero n] <;> ring

theorem component_analytic(n m:ℕ)(z t:ℝ)(j:Fin (m+1)):
    AnalyticAt ℝ (mgf (component n m z j) (prodLaw m)) t:=analyticAt_mgf (component_domain n m z t j)
theorem weighted_analytic(n m:ℕ)(z t:ℝ):
    AnalyticAt ℝ (fun t↦pref n m z*∑j:Fin (m+1),mgf (component n m z j) (prodLaw m) t) t:=by
  apply analyticAt_const.mul
  exact Finset.analyticAt_fun_sum univ (fun j _↦component_analytic n m z t j)

theorem measured_jets(n:ℕ){z:ℝ}(Z:0<z)(k:ℕ)(t:ℝ):
    iteratedDeriv k (areaSource n z) t=
      ∑m∈range (n+1),pref n m z*∑j:Fin (m+1),∫x,(component n m z j x)^k*exp (t*component n m z j x) ∂prodLaw m:=by
  rw [←show mix n z=areaSource n z from funext (mix_exact n Z)]
  unfold mix
  rw [iteratedDeriv_fun_sum (fun m _↦(weighted_analytic n m z t).contDiffAt)]
  apply sum_congr rfl;intro m _
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_fun_sum (fun j _↦(component_analytic n m z t j).contDiffAt)]
  congr 1
  apply sum_congr rfl
  intro j _
  exact iteratedDeriv_mgf (component_domain n m z t j) k

theorem component_poly_L1(n m:ℕ)(z:ℝ)(j:Fin (m+1))(p:ℝ[X]):
    Integrable (fun x↦p.eval (component n m z j x)) (prodLaw m):=by
  have E(x:cartan (m+1)×ℝ):p.eval (component n m z j x)=
      ∑k∈range (p.natDegree+1),p.coeff k*(component n m z j x)^k:=by
    simpa only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] using congrArg (fun q:ℝ[X]↦q.eval (component n m z j x)) p.as_sum_range_C_mul_X_pow
  simp_rw [E]
  apply integrable_finsetSum
  intro k _
  apply Integrable.const_mul
  simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet (component_domain n m z 0 j) k

def read(n:ℕ)(z:ℝ)(p:ℝ[X]):ℝ:=∑m∈range (n+1),pref n m z*∑j:Fin (m+1),∫x,p.eval (component n m z j x) ∂prodLaw m
def F(n:ℕ)(z:ℝ):Functional where
  toFun:=read n z
  map_add':=fun p q↦by
    unfold read;simp only [eval_add,integral_add (component_poly_L1 n _ z _ p) (component_poly_L1 n _ z _ q),sum_add_distrib,mul_add]
  map_smul':=fun r p↦by
    unfold read;simp only [Polynomial.smul_eq_C_mul,eval_mul,eval_C,integral_const_mul,←mul_sum,smul_eq_mul,RingHom.id_apply]
    rw [mul_sum];apply sum_congr rfl;intro m _;ring

theorem unit_mass(n:ℕ){z:ℝ}(Z:0<z):F n z 1=1:=by
  have P:0<W (n+1) 0 z:=by
    unfold W
    rw [DefectFiniteLoop.D,P_eval]
    positivity [assoc_positive (show 0<n+1 by omega) Z.le]
  have H:=measured_jets n Z 0 0
  simp only [iteratedDeriv_zero,pow_zero,zero_mul,exp_zero,mul_one] at H
  have J:areaSource n z 0=1:=by
    unfold areaSource
    simp [P.ne']
  rw [J] at H
  change read n z 1=1
  unfold read
  simp only [eval_one]
  exact H.symm

theorem component_nonneg(n m:ℕ)(z:ℝ)(j:Fin (m+1))(p:ℝ[X]):
    0≤∫x,(p^2).eval (component n m z j x) ∂prodLaw m:=by
  apply integral_nonneg;intro x
  change 0≤(p^2).eval (component n m z j x)
  rw [eval_pow];positivity

theorem noise_pos{n:ℕ}(N:0<n){z:ℝ}(Z:0<z):0<noise n 0 z:=by
  unfold noise
  rw [show c (0+1)=0 by norm_num [c],sub_zero,c_form (by omega : 0<n+1)]
  apply sqrt_pos.mpr
  have E:0<((n+1:ℕ):ℝ)-1:=by
    have Q:0<(n:ℝ):=by exact_mod_cast N
    simpa using Q
  positivity

theorem first_component_pos{n:ℕ}(N:0<n){z:ℝ}(Z:0<z){p:ℝ[X]}(P:p≠0):
    0<∫x,(p^2).eval (component n 0 z 0 x) ∂prodLaw 0:=by
  have V:=noise_pos N Z
  have J(x:cartan 1×ℝ):component n 0 z 0 x=noise n 0 z*x.2:=by unfold component traceFree; simp
  simp_rw [J]
  let q:=p.comp (C (noise n 0 z)*X)
  have H:q≠0:=by
    intro E
    have T:=congrArg (fun r:ℝ[X]↦r.comp (C (noise n 0 z)⁻¹*X)) E
    unfold q at T
    rw [comp_assoc,zero_comp] at T
    have S:(C (noise n 0 z)*X).comp (C (noise n 0 z)⁻¹*X)=X:=by
      rw [mul_comp,C_comp,X_comp,←mul_assoc,←C_mul,mul_inv_cancel₀ V.ne',C_1,one_mul]
    rw [S,comp_X] at T;exact P T
  have E(x:cartan 1×ℝ):(p^2).eval (noise n 0 z*x.2)=(1:ℝ)*(q^2).eval x.2:=by simp [q,eval_comp]
  simp_rw [E]
  rw [prodLaw,integral_prod_mul (fun _ : cartan 1↦(1:ℝ)) (fun y:ℝ↦(q^2).eval y),integral_weylMeasure]
  simp only [mul_one]
  have Vp:0<∫x:cartan 1,weylWeight x ∂gaussianCartan 1:=by
    simpa [partition,sourceIntegral,sourceWeight] using partition_pos 1
  have G:0<∫y:ℝ,(q^2).eval y ∂stdGaussian:=by simpa [gaussian,gaussianPoly] using gaussian_positive H
  exact mul_pos Vp G

theorem strict_positive{n:ℕ}(N:0<n){z:ℝ}(Z:0<z):Positive (F n z):=by
  intro p P
  change 0<read n z (p^2)
  unfold read
  apply sum_pos' (fun m _↦mul_nonneg (pref_pos n m Z).le (sum_nonneg (fun j _↦component_nonneg n m z j p)))
  refine ⟨0,mem_range.mpr (by omega),?_⟩
  apply mul_pos (pref_pos n 0 Z)
  rw [Fin.sum_univ_one]
  exact first_component_pos N Z P

theorem arbitrary_gram{n:ℕ}(N:0<n){z:ℝ}(Z:0<z)(k:ℕ):(gram (F n z) k).PosDef:=gram_pos _ (strict_positive N Z) k
theorem arbitrary_monic{n:ℕ}(N:0<n){z:ℝ}(Z:0<z)(k:ℕ):
    (primary (F n z) k).natDegree=k∧
    (∀p:ℝ[X],p.natDegree<k→F n z (p*primary (F n z) k)=0)∧0<norm (F n z) k:=
  ⟨primary_degree _ k,fun p H↦orthogonal_to_lower _ (strict_positive N Z) _ H,norm_pos _ (strict_positive N Z) _⟩
theorem measured_gram(n:ℕ){z:ℝ}(Z:0<z)(k:ℕ)(i j:Fin k):
    gram (F n z) k i j=iteratedDeriv (i.val+j.val) (areaSource n z) 0:=by
  rw [measured_jets n Z]
  unfold gram
  change read n z (X^(i.val+j.val))=_
  unfold read
  simp
#print axioms mix_exact
#print axioms measured_jets
#print axioms unit_mass
#print axioms strict_positive
#print axioms arbitrary_monic
#print axioms measured_gram
end AdS5CFT4.Localization.DefectSUArea
