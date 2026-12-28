import Mathlib
noncomputable section
namespace AdS5CFT4.Moduli.D3CoulombPhoton
open Matrix Filter Real Finset
open scoped BigOperators Topology

def gdiag(s:ℝ)(i:Fin 10):ℝ:=if i=0 then -s⁻¹ else if i.val<4 then s⁻¹ else s
def metric(s:ℝ):Matrix (Fin 10) (Fin 10) ℝ:=diagonal (gdiag s)
theorem actual_det {s:ℝ}(hs:0<s): (metric s).det= -s^2:=by
  rw [metric,det_diagonal]
  simp [gdiag,Fin.prod_univ_succ] <;> field_simp [hs.ne'] <;> ring
theorem actual_Hodge_weight {s:ℝ}(hs:0<s)(i j k:Fin 10)(hi:i.val<4)(hj:j.val<4)(hk:4≤k.val):
    sqrt (-(metric s).det)*|(gdiag s i)⁻¹*(gdiag s j)⁻¹*(gdiag s k)⁻¹|=s^2:=by
  have A : ∀q:Fin 10,q.val<4 → |(gdiag s q)⁻¹|=s:=by
    intro q hq;by_cases h:q=0 <;> simp [gdiag,h,hq,abs_of_pos hs]
  have hko:k≠0:=by intro e;subst k;norm_num at hk
  have B:|(gdiag s k)⁻¹|=s⁻¹:=by simp [gdiag,hko,show ¬k.val<4 from not_lt_of_ge hk,abs_of_nonneg (inv_nonneg.mpr hs.le)]
  rw [actual_det hs,neg_neg,Real.sqrt_sq hs.le,abs_mul,abs_mul,A i hi,A j hj,B]
  field_simp [hs.ne'] <;>ring

def q1(h a dh da:ℝ):ℝ:=da/h-a*dh/h^2
def q2(h a dh da ddh dda:ℝ):ℝ:=dda/h-a*ddh/h^2-2*dh*da/h^2+2*a*dh^2/h^3
theorem actual_quotient_jets {h a dh da:ℝ→ℝ}{t hh aa:ℝ}
    (hn:h t≠0)(jH:HasDerivAt h (dh t) t)(jA:HasDerivAt a (da t) t)
    (jH2:HasDerivAt dh hh t)(jA2:HasDerivAt da aa t):
    HasDerivAt (fun x=>a x/h x) (q1 (h t) (a t) (dh t) (da t)) t ∧
      HasDerivAt (fun x=>q1 (h x) (a x) (dh x) (da x)) (q2 (h t) (a t) (dh t) (da t) hh aa) t:=by
  constructor
  · apply (jA.div jH hn).congr_deriv;unfold q1;field_simp [hn] <;>ring
  · apply ((jA2.div jH hn).sub (((jA.mul jH2).div (jH.pow 2) (pow_ne_zero _ hn)))).congr_deriv
    unfold q2;simp only [Pi.pow_apply,Pi.mul_apply];field_simp [hn];ring
private theorem weighted_axis {h a dh da ddh dda:ℝ}(hn:h≠0):
    h*q2 h a dh da ddh dda+2*dh*q1 h a dh da=dda-(a/h)*ddh:=by
  unfold q1 q2;field_simp [hn];ring

theorem actual_harmonic_quotient {h a:ℝ}(hn:h≠0)(dh da ddh dda:Fin 6→ℝ)
    (hH:∑j,ddh j=0)(ha:∑j,dda j=0):
    h*(∑ j,q2 h a (dh j) (da j) (ddh j) (dda j))+2*(∑ j,dh j*q1 h a (dh j) (da j))=0:=by
  rw [Finset.mul_sum,Finset.mul_sum,←sum_add_distrib]
  have E : ∀j,h*q2 h a (dh j) (da j) (ddh j) (dda j)+2*(dh j*q1 h a (dh j) (da j))=dda j-(a/h)*ddh j := by intro j;rw [←mul_assoc,weighted_axis hn]
  simp_rw [E]
  rw [sum_sub_distrib,←Finset.mul_sum,ha,hH]
  ring
theorem actual_helicity_equation (h lap dot:ℝ):
    (-Complex.I)*((h*lap+dot:ℝ):ℂ)-Complex.I*(dot:ℂ)=0 ↔ h*lap+2*dot=0:=by
  have e:(-Complex.I)*((h*lap+dot:ℝ):ℂ)-Complex.I*(dot:ℂ)=(-Complex.I)*((h*lap+2*dot:ℝ):ℂ):=by push_cast;ring
  rw [e,mul_eq_zero]
  simp only [neg_eq_zero,Complex.I_ne_zero,false_or]
  exact_mod_cast (show ((h*lap+2*dot:ℝ):ℂ)=0 ↔ h*lap+2*dot=0 by exact_mod_cast Iff.rfl)

def pair1(h a b dh da db:ℝ):ℝ:=q1 h (a*b) dh (da*b+a*db)
def pair2(h a b dh da db ddh dda ddb:ℝ):ℝ:=q2 h (a*b) dh (da*b+a*db) ddh (dda*b+2*da*db+a*ddb)
theorem actual_pair_jets {h a b dh da db:ℝ→ℝ}{t hh aa bb:ℝ}
    (hn:h t≠0)(jH:HasDerivAt h (dh t) t)(jA:HasDerivAt a (da t) t)(jB:HasDerivAt b (db t) t)
    (jH2:HasDerivAt dh hh t)(jA2:HasDerivAt da aa t)(jB2:HasDerivAt db bb t):
    HasDerivAt (fun x=>a x*b x/h x) (pair1 (h t) (a t) (b t) (dh t) (da t) (db t)) t ∧
    HasDerivAt (fun x=>pair1 (h x) (a x) (b x) (dh x) (da x) (db x)) (pair2 (h t) (a t) (b t) (dh t) (da t) (db t) hh aa bb) t:=by
  have j2:HasDerivAt (fun x=>da x*b x+a x*db x) (aa*b t+2*da t*db t+a t*bb) t:=by
    apply (((jA2.mul jB).add (jA.mul jB2))).congr_deriv;ring
  exact actual_quotient_jets hn jH (jA.mul jB) jH2 j2
private theorem pair_axis {h a b dh da db ddh dda ddb:ℝ}(hn:h≠0):
    pair2 h a b dh da db ddh dda ddb = (b/h)*dda+(a/h)*ddb-(a*b/h^2)*ddh+2*h*q1 h a dh da*q1 h b dh db:=by
  unfold pair2 q1 q2;field_simp [hn];ring
theorem actual_pair_divergence {h a b:ℝ}(hn:h≠0)(dh da db ddh dda ddb:Fin 6→ℝ)
    (hH:∑j,ddh j=0)(hA:∑j,dda j=0)(hB:∑j,ddb j=0):
    (∑j,pair2 h a b (dh j) (da j) (db j) (ddh j) (dda j) (ddb j))=
       2*h*(∑j,q1 h a (dh j) (da j)*q1 h b (dh j) (db j)):=by
  simp_rw [pair_axis hn,mul_assoc (2*h)]
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,hH,hA,hB]
  simp only [mul_zero,add_zero,sub_zero,zero_add]
  rw [Finset.mul_sum]
theorem actual_scaled_flux {r h a b dh da db:ℝ}(hr:r≠0)(hn:h≠0):
    r^5*pair1 h a b dh da db=pair1 (r^4*h) (r^4*a) (r^4*b) (r^5*dh) (r^5*da) (r^5*db):=by
  unfold pair1 q1;field_simp [hr,hn] <;>ring

theorem finite_flux_limit {T:Type*}{l:Filter T}{h a b dh da db:T→ℝ}{hh aa bb:ℝ}
    (hp:hh≠0)(H:Tendsto h l (𝓝 hh))(A:Tendsto a l (𝓝 aa))(B:Tendsto b l (𝓝 bb))
    (DH:Tendsto dh l (𝓝 (-4*hh)))(DA:Tendsto da l (𝓝 (-4*aa)))(DB:Tendsto db l (𝓝 (-4*bb))):
    Tendsto (fun t=>pair1 (h t) (a t) (b t) (dh t) (da t) (db t)) l (𝓝 (-4*aa*bb/hh)):=by
  have j:=(((DA.mul B).add (A.mul DB)).div H hp).sub (((A.mul B).mul DH).div (H.pow 2) (pow_ne_zero _ hp))
  convert j using 1
  · rfl
  · field_simp [hp];ring

theorem flat_flux_limit {T:Type*}{l:Filter T}{h a b dh da db:T→ℝ}{aa bb dhh daa dbb:ℝ}
    (H:Tendsto h l atTop)(A:Tendsto a l (𝓝 aa))(B:Tendsto b l (𝓝 bb))
    (DH:Tendsto dh l (𝓝 dhh))(DA:Tendsto da l (𝓝 daa))(DB:Tendsto db l (𝓝 dbb)):
    Tendsto (fun t=>pair1 (h t) (a t) (b t) (dh t) (da t) (db t)) l (𝓝 0):=by
  have j:=(((DA.mul B).add (A.mul DB)).div_atTop H).sub (((A.mul B).mul DH).div_atTop ((tendsto_pow_atTop (by norm_num : (2:ℕ)≠0)).comp H))
  simpa [pair1,q1] using j

theorem actual_gauss_limit {I T:Type*}[Fintype I]{l:Filter T}{E A:T→ℝ}{B:I→T→ℝ}{out:ℝ}{inside:I→ℝ}
    (hA:Tendsto A l (𝓝 out))(hB:∀k,Tendsto (B k) l (𝓝 (inside k)))
    (gauss:∀ᶠ t in l,2*E t=A t-∑k:I,B k t):
    Tendsto E l (𝓝 ((out-∑k:I,inside k)/2)):=by
  have hb:Tendsto (fun t=>∑k:I,B k t) l (𝓝 (∑k:I,inside k)):=tendsto_finsetSum _ (fun k _=>hB k)
  apply ((hA.sub hb).div_const (2:ℝ)).congr'
  filter_upwards [gauss] with t h
  linarith

variable {I:Type*}[Fintype I][DecidableEq I]
def total(Q:I→ℝ):ℝ:=∑i,Q i
def gram(Q:I→ℝ)(i j:I):ℝ:=2*π^2*π*((if i=j then Q i else 0)-Q i*Q j/total Q)
theorem actual_relative_flux_matrix (Q:I→ℝ)(i j:I):
    ((-4*π^3*Q i*Q j/total Q)-(∑k:I,-4*π^3*(if i=k ∧ j=k then Q k else 0)))/2=gram Q i j:=by
  have h:(∑k:I,if i=k ∧ j=k then Q k else 0)=(if i=j then Q i else 0):=by
    by_cases e:i=j
    · subst j;simp [eq_comm]
    · rw [if_neg e];apply sum_eq_zero;intro k _;exact if_neg (fun h=>e (h.1.trans h.2.symm))
  rw [←Finset.mul_sum,h]
  unfold gram;ring

def mean(Q x:I→ℝ):ℝ:=(∑i,Q i*x i)/total Q
def variance(Q x:I→ℝ):ℝ:=∑i,Q i*(x i-mean Q x)^2
theorem actual_relative_variance {Q:I→ℝ}(hn:total Q≠0)(x:I→ℝ):
    (∑i,Q i*x i^2)-(∑i,Q i*x i)^2/total Q=variance Q x:=by
  have j:∀i:I,Q i*(x i-mean Q x)^2=Q i*x i^2-2*mean Q x*(Q i*x i)+(mean Q x)^2*Q i:=by intro i;ring
  unfold variance;rw [show (∑i,Q i*(x i-mean Q x)^2)=∑i,(Q i*x i^2-2*mean Q x*(Q i*x i)+(mean Q x)^2*Q i) by simp_rw [j]]
  rw [sum_add_distrib,sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]
  unfold mean total at *
  field_simp [hn];ring
theorem actual_null_common (Q:I→ℝ)(hq:∀i,0<Q i)(x:I→ℝ):
    variance Q x=0 ↔ ∀i,x i=mean Q x:=by
  constructor
  · intro h i
    have hp:∀j:I,0≤Q j*(x j-mean Q x)^2:=fun j=>mul_nonneg (hq j).le (sq_nonneg _)
    have hh:=single_le_sum (fun j (_:j∈(univ:Finset I))=>hp j) (mem_univ i)
    change Q i*(x i-mean Q x)^2≤variance Q x at hh
    rw [h] at hh
    have hz:Q i*(x i-mean Q x)^2=0:=le_antisymm hh (hp i)
    have hz2: (x i-mean Q x)^2=0:=(mul_eq_zero.mp hz).resolve_left (hq i).ne'
    by_contra ne; exact (pow_ne_zero 2 (sub_ne_zero.mpr ne)) hz2
  · intro h;unfold variance;simp [h]
theorem actual_block_trace (n:I→ℕ)(x:I→ℝ):
    (∑p:(Σ i:I,Fin (n i)),(x p.1-mean (fun i=>(n i:ℝ)) x)^2)=variance (fun i=>(n i:ℝ)) x:=by
  change (∑ p:(Σ i:I,Fin (n i)),(fun i (_:Fin (n i))=>(x i-mean (fun i=>(n i:ℝ)) x)^2) p.1 p.2)=_
  rw [Fintype.sum_sigma]
  simp [variance,nsmul_eq_mul]
#print axioms actual_Hodge_weight
#print axioms actual_quotient_jets
#print axioms actual_pair_divergence
#print axioms actual_scaled_flux
#print axioms actual_relative_flux_matrix
#print axioms actual_null_common
end AdS5CFT4.Moduli.D3CoulombPhoton
