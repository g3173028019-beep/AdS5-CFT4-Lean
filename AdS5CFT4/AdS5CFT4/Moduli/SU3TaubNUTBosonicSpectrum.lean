import Mathlib
noncomputable section
namespace AdS5CFT4.Moduli.SU3TaubNUTSpectrum
open Real Set MeasureTheory
open scoped BigOperators

def xroot(d n:ℝ):ℝ:=d/(1+sqrt (1+d/n^2))
theorem root_physical {d n:ℝ}(hd:0<d)(hn:0<n):
    0<xroot d n ∧ xroot d n<d/2 ∧ 2*xroot d n+(xroot d n)^2/n^2=d:=by
  let s:=sqrt (1+d/n^2)
  have hs:s^2=1+d/n^2:=Real.sq_sqrt (by positivity)
  have hp : 0 ≤ s := Real.sqrt_nonneg _
  have h1:1<s:=by nlinarith [div_pos hd (sq_pos_of_pos hn)]
  have hs1:0<1+s:=by linarith
  have eqd:d=n^2*(s^2-1):=by rw [hs];field_simp [hn.ne'] <;>ring
  have eqx:xroot d n=n^2*(s-1):=by
    change d/(1+s)=_
    apply (div_eq_iff hs1.ne').2
    calc d=n^2*(s^2-1):=eqd
         _=n^2*(s-1)*(1+s):=by ring
  refine ⟨by unfold xroot;positivity,?_,?_⟩
  · change d/(1+s)<d/2
    exact div_lt_div_of_pos_left hd (by norm_num) (by linarith)
  · rw [eqx]
    calc _ = n^2*(s^2-1) := by field_simp [hn.ne'] <;> ring
         _ = d := eqd.symm

def psi(j k r:ℝ):ℝ:=r^j*exp (-k*r)
def psi1(j k r:ℝ):ℝ:=(j*r^(j-1)-k*r^j)*exp (-k*r)
def psi2(j k r:ℝ):ℝ:=(j*(j-1)*r^(j-2)-2*k*j*r^(j-1)+k^2*r^j)*exp (-k*r)
lemma expjet(k r:ℝ):HasDerivAt (fun x:ℝ=>exp (-k*x)) (-k*exp (-k*r)) r:=by
  simpa [mul_comm] using (((hasDerivAt_id r).const_mul (-k)).exp)
theorem actual_radial_jets {r:ℝ}(hr:0<r)(j k:ℝ):
    HasDerivAt (psi j k) (psi1 j k r) r ∧ HasDerivAt (psi1 j k) (psi2 j k r) r:=by
  have A:HasDerivAt (fun x:ℝ=>x^j) (j*r^(j-1)) r:=Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have B:HasDerivAt (fun x:ℝ=>x^(j-1)) ((j-1)*r^(j-1-1)) r:=Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  constructor
  · apply (A.mul (expjet k r)).congr_deriv;unfold psi1;ring
  · apply (((B.const_mul j).sub (A.const_mul k)).mul (expjet k r)).congr_deriv
    unfold psi2;simp only [Pi.sub_apply];rw [show j-1-1=j-2 by ring];ring

def radialCore(j k r:ℝ):ℝ:=psi2 j k r+2/r*psi1 j k r-j*(j+1)/r^2*psi j k r
theorem actual_reduced_Coulomb {r:ℝ}(hr:0<r)(j k:ℝ):
    radialCore j k r=(k^2-2*k*(j+1)/r)*psi j k r:=by
  unfold radialCore psi psi1 psi2
  rw [Real.rpow_sub hr j 1,Real.rpow_sub hr j 2,Real.rpow_one,show r^(2:ℝ)=r^2 by norm_num]
  field_simp [hr.ne'];ring

def V(r:ℝ):ℝ:=1+1/r
def TN(s a j k r:ℝ):ℝ:=(-radialCore j k r-s^2/r^2*psi j k r+a^2*psi j k r)/(2*V r)+s^2*V r/2*psi j k r
private theorem coeff {r n:ℝ}(hr:0<r)(hn:0<n)(s a x:ℝ)(hx:2*x+x^2/n^2=a^2-s^2):
    (-( (x/n)^2-2*(x/n)*n/r)-s^2/r^2+a^2)/(2*V r)+s^2*V r/2=s^2+x:=by
  have hv:0<V r:=by unfold V;positivity
  have h:(-( (x/n)^2-2*(x/n)*n/r)-s^2/r^2+a^2)/(2*V r)+s^2*V r/2-(s^2+x)=
      (a^2-s^2-2*x-x^2/n^2)/(2*V r):=by unfold V;field_simp [hr.ne',hn.ne',show r+1≠0 by linarith];ring
  have z:a^2-s^2-2*x-x^2/n^2=0:=by linarith
  rw [z,zero_div] at h
  linarith
theorem actual_TN_bound {r j s a:ℝ}(hr:0<r)(hj:0≤j)(ha:s^2<a^2):
    let x:=xroot (a^2-s^2) (j+1); let k:=x/(j+1)
    0<k ∧ TN s a j k r=(s^2+x)*psi j k r ∧
    0<(a^2+s^2)/2-(s^2+x) ∧ (a^2+s^2)/2-(s^2+x)=x^2/(2*(j+1)^2):=by
  dsimp only
  obtain ⟨hp,hl,he⟩:=root_physical (sub_pos.mpr ha) (show 0<j+1 by linarith)
  let x:=xroot (a^2-s^2) (j+1)
  change 0<x/(j+1) ∧ TN s a j (x/(j+1)) r=(s^2+x)*psi j (x/(j+1)) r ∧ 0<(a^2+s^2)/2-(s^2+x) ∧ (a^2+s^2)/2-(s^2+x)=x^2/(2*(j+1)^2)
  refine ⟨div_pos hp (by linarith),?_,by linarith,?_⟩
  · rw [TN,actual_reduced_Coulomb hr]
    calc _ = ((-((x/(j+1))^2-2*(x/(j+1))*(j+1)/r)-s^2/r^2+a^2)/(2*V r)+s^2*V r/2)*psi j (x/(j+1)) r:=by ring
         _ = _ := by rw [coeff hr (show 0<j+1 by linarith) s a x he]
  · change 2*x+x^2/(j+1)^2=a^2-s^2 at he
    have Q : (j+1)≠0:=by linarith
    field_simp [Q] at he ⊢
    linear_combination (-1:ℝ)*he

def Rho(j k r:ℝ):ℝ:=V r*r^2*(psi j k r)^2
lemma rho_expansion {r:ℝ}(hr:0<r)(j k:ℝ):Rho j k r=r^(2*j+2)*exp (-(2*k*r))+r^(2*j+1)*exp (-(2*k*r)):=by
  unfold Rho V psi
  have hpow : (r^j)^2=r^(2*j):=by rw [←Real.rpow_mul_natCast hr.le];norm_num [mul_comm]
  have hexp : exp (-k*r)^2=exp (-(2*k*r)):=by rw [pow_two,←Real.exp_add];congr 1;ring
  rw [mul_pow,hpow,hexp,Real.rpow_add hr,Real.rpow_add hr,Real.rpow_one,show r^(2:ℝ)=r^2 by norm_num]
  field_simp [hr.ne'] <;>ring
theorem actual_L2 {j k:ℝ}(hj:0≤j)(hk:0<k):
    IntegrableOn (Rho j k) (Ioi 0) ∧ (∫r in Ioi (0:ℝ),Rho j k r) =
      (1/(2*k))^(2*j+3)*Gamma (2*j+3)+(1/(2*k))^(2*j+2)*Gamma (2*j+2):=by
  have A:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=(1:ℝ)) (s:=2*j+2) (b:=2*k) (by linarith) (by norm_num) (by positivity)
  have B:=integrableOn_rpow_mul_exp_neg_mul_rpow (p:=(1:ℝ)) (s:=2*j+1) (b:=2*k) (by linarith) (by norm_num) (by positivity)
  simp only [Real.rpow_one,neg_mul] at A B
  have eq:∀r∈Ioi (0:ℝ),Rho j k r=r^(2*j+2)*exp (-(2*k*r))+r^(2*j+1)*exp (-(2*k*r)):=fun r hr=>rho_expansion hr j k
  refine ⟨(A.add B).congr_fun (fun r hr=>(eq r hr).symm) measurableSet_Ioi,?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi eq,integral_add A B]
  have c:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2*j+3) (r:=2*k) (by linarith) (by positivity)
  have d:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2*j+2) (r:=2*k) (by linarith) (by positivity)
  rw [show 2*j+3-1=2*j+2 by ring] at c
  rw [show 2*j+2-1=2*j+1 by ring] at d
  rw [c,d]
#print axioms actual_radial_jets
#print axioms actual_TN_bound
#print axioms actual_L2
end AdS5CFT4.Moduli.SU3TaubNUTSpectrum
