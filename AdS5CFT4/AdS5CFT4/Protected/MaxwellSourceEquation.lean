import AdS5CFT4.Protected.MaxwellSourceField
/-! # Homogeneous five-dimensional Maxwell equations for the actual source kernel
With both Maxwell indices raised sqrt(g)F^{mn}=Fᶜᵒᵒʳᵈ_mn/z.
Two contractions of the differentiated numerator cancel. The equation
holds for every coordinate component and every interior observation point. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MaxwellSource
open Real Filter VectorExchange
open scoped Topology

private def numPrime (p a:V) (k m n i:Five):=
  det2 m n i*(2*(p k-a k))-2*(del i k*y0 (p-a) m n+(p i-a i)*(del m 0*del n k-del n 0*del m k))-
    2*(del 0 k*mix (p-a) m n i+p 0*(del m k*del n i-del n k*del m i))

private lemma numericalD (p a:V) (k m n i:Five):
    HasDerivAt (fun t=>numerF (seg p k t) a m n i) (numPrime p a k m n i) 0:=by
  have X:=fun j=>(pD p k j).sub_const (a j)
  have Y:=((X n).const_mul (del m 0)).sub ((X m).const_mul (del n 0))
  have Z:=((X m).mul_const (del n i)).sub ((X n).mul_const (del m i))
  have H:=(((qD p a k).const_mul (det2 m n i)).sub (((X i).mul Y).const_mul 2)).sub (((pD p k 0).mul Z).const_mul 2)
  convert H using 1
  · funext t;simp only [numerF,mix,y0,Pi.sub_apply,Pi.mul_apply];ring
  · simp only [numPrime,mix,y0,Pi.sub_apply,Pi.mul_apply,seg0] <;> ring

private lemma densityD {p a:V} (hz:0<p 0) (ha:a 0=0) (C:ℝ) (k m n i:Five):
    dir (fun w=>fluxDensity C a i w m n) p k=
      (2*C/(Q p a)^4)*(numPrime p a k m n i)-
      (16*C/(Q p a)^5)*((p k-a k)*numerF p a m n i):=by
  have D:0<Q p a:=qpos hz ha
  have H:=((numericalD p a k m n i).const_mul (2*C)).div ((qD p a k).pow 4) (by simpa using pow_ne_zero 4 D.ne')
  unfold dir;rw [show deriv (fun t=>fluxDensity C a i (seg p k t) m n) 0=_ from H.deriv]
  simp only [Pi.pow_apply,seg0];norm_num;field_simp [D.ne'] <;> ring

private lemma divergence_num (p a:V) (n i:Five):
    (∑ m:Five,numPrime p a m m n i)=8*((p i-a i)*del n 0-p 0*del n i):=by
  let W:=(p i-a i)*del n 0-p 0*del n i
  have e (m:Five):numPrime p a m m n i=2*W+(if m=n then -2*W else 0):=by
    unfold numPrime det2 mix y0 W;dsimp only [Pi.sub_apply]
    have LH:del i m=del m i:=del_symm _ _
    have KH:del 0 m=del m 0:=del_symm _ _
    simp only [LH,KH,del_self]
    by_cases H:m=n
    · subst m;simp only [if_true,del_self];ring
    · rw [if_neg H,show del n m=0 by simp [del,Ne.symm H]];ring
  simp_rw [e,Finset.sum_add_distrib];simp;dsimp only [W];ring

private lemma weighted_num {p a:V} (ha:a 0=0) (n i:Five) :
    (∑ m:Five,(p m-a m)*numerF p a m n i)=Q p a*((p i-a i)*del n 0-p 0*del n i):=by
  let W:=(p i-a i)*del n 0-p 0*del n i
  have e (m:Five):(p m-a m)*numerF p a m n i=
      (if m=0 then Q p a*p 0*del n i-2*(p i-a i)*p 0*(p n-a n) else 0)+
      (if m=i then -Q p a*(p i-a i)*del n 0+2*p 0*(p i-a i)*(p n-a n) else 0)+
      (2*W)*(p m-a m)^2:=by
    unfold numerF det2 mix y0 W;dsimp only [Pi.sub_apply]
    by_cases H:m=0
    · subst m;by_cases J:(0:Five)=i
      · subst i;by_cases Z:n=0 <;> simp [del,ha,Z] <;> ring <;> simp
      · rw [if_pos rfl,if_neg J,del_self,show del 0 i=0 by simp [del,J],ha];ring
    · rw [if_neg H,show del m 0=0 by simp [del,H]]
      by_cases J:m=i
      · subst m;rw [if_pos rfl,del_self];ring
      · rw [if_neg J,show del m i=0 by simp [del,J]];ring
  simp_rw [e,Finset.sum_add_distrib,←Finset.mul_sum];simp;change _+2*W*Q p a=_;unfold W;ring

/-- Conformal-coordinate Maxwell divergence of the measured curl, including both inverse metrics. -/
def maxwell (C:ℝ) (a:V) (i:Five) (p:V) (n:Five) :=∑ m:Five,dir (fun w=>curl C a i w m n/w 0) p m

theorem homogeneous {p a:V} (hz:0<p 0) (ha:a 0=0) (C:ℝ) (i n:Five): maxwell C a i p n=0:=by
  have e (m:Five):dir (fun w=>curl C a i w m n/w 0) p m=dir (fun w=>fluxDensity C a i w m n) p m:=by
    have P:∀ᶠ t in 𝓝 (0:ℝ),0<seg p m t 0:=(pD p m 0).continuousAt.eventually (by simpa using (lt_mem_nhds hz))
    have E:(fun t=>curl C a i (seg p m t) m n/seg p m t 0)=ᶠ[𝓝 0] fun t=>fluxDensity C a i (seg p m t) m n:=
      P.mono fun t hp=>measured_curl hp ha C i m n
    exact E.deriv_eq
  unfold maxwell;simp_rw [e,densityD hz ha,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [divergence_num,weighted_num ha];field_simp [(qpos hz ha).ne'] <;> ring
end AdS5CFT4.Protected.Witten.MaxwellSource
#print axioms AdS5CFT4.Protected.Witten.MaxwellSource.homogeneous
