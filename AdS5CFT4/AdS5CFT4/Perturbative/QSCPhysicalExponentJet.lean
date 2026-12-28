import AdS5CFT4.Perturbative.QSCActualShiftAsymptotic
import AdS5CFT4.Perturbative.QSCPhysicalQTransport

/-! The physical leading QSC exponent equation is derived
from the actual shifted matrix system and controlled two-term
large-u powers on its two neighboring horizontal rays.
The common subleading coefficient is part of the original
large-u ansatz (1504.06640v3 Eq.3.1); no unjustified
differentiation of a mere leading equivalence. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Filter Matrix BigOperators
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def leadP(p:ℂ→Vec4)(m:Vec4)(a:Fin 4)(t:ℝ):ℂ:=p (t:ℂ) a/(t:ℂ)^(-m a)
def leadR(r:ℂ→Vec4)(m:Vec4)(b:Fin 4)(t:ℝ):ℂ:=r (t:ℂ) b/(t:ℂ)^(m b-1)
def leadQ(q:ℂ→Mat4)(m h:Vec4)(a i:Fin 4)(δ:ℂ)(t:ℝ):ℂ:=
  shiftNormalized (fun u=>q u a i) (h i-m a) δ t

theorem normalized_vertex(base ma mb h p r q:ℂ)(B:base≠0):
    base*((p*r*q)/base^(h-ma))=
      (p/base^(-ma))*(r/base^(mb-1))*(q/base^(h-mb)):=by
  have E:base^(-ma)*base^(mb-1)*base^(h-mb)=base^(h-ma-1):=by
    rw [←cpow_add _ _ B,←cpow_add _ _ B]
    congr 1
    ring
  calc
    _=p*r*q/base^(h-ma-1):=by
      rw [cpow_sub (h-ma) 1 B,cpow_one]
      field_simp [cpow_ne_zero_iff.mpr (Or.inl B),B]
    _=p*r*q/(base^(-ma)*base^(mb-1)*base^(h-mb)):=by rw [E]
    _=_:=by simp [div_eq_mul_inv,_root_.mul_inv_rev] <;> ring

def QQAt(p r:ℂ→Vec4)(q:ℂ→Mat4)(u:ℂ):Prop:=
  upper q u-lower q u= -(vecMulVec (p u) (r u)*upper q u)

def RightRayQQ(p r:ℂ→Vec4)(q:ℂ→Mat4):Prop:=
  ∀ᶠ t:ℝ in atTop,QQAt p r q (t:ℂ)

theorem actual_scaled_QQ_at(p r:ℂ→Vec4)(q:ℂ→Mat4)(m h:Vec4)
    (a i:Fin 4){t:ℝ}(T:0<t)(H:QQAt p r q (t:ℂ)):
    (t:ℂ)*(leadQ q m h a i (I/2) t-leadQ q m h a i (-I/2) t)=
      -(leadP p m a t*(∑ b:Fin 4,leadR r m b t*leadQ q m h b i (I/2) t)):=by
  have J:=congrArg (fun M:Mat4=>M a i) H
  simp only [Matrix.sub_apply,Matrix.neg_apply,Matrix.mul_apply,vecMulVec_apply] at J
  change q ((t:ℂ)+I/2) a i-q ((t:ℂ)-I/2) a i=
    -(∑b:Fin 4,p (t:ℂ) a*r (t:ℂ) b*q ((t:ℂ)+I/2) b i) at J
  have E:(t:ℂ)+(-I/2)=(t:ℂ)-I/2:=by ring
  have N:(t:ℂ)≠0:=Complex.ofReal_ne_zero.mpr T.ne'
  unfold leadQ shiftNormalized
  rw [E]
  calc
    _=(t:ℂ)*((q ((t:ℂ)+I/2) a i-q ((t:ℂ)-I/2) a i)/(t:ℂ)^(h i-m a)):=by ring
    _= -∑b:Fin 4,(t:ℂ)*((p (t:ℂ) a*r (t:ℂ) b*q ((t:ℂ)+I/2) b i)/(t:ℂ)^(h i-m a)):=by
      rw [J,neg_div,Finset.sum_div,_root_.mul_neg,Finset.mul_sum]
    _=_:=by
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      unfold leadP leadR
      rw [normalized_vertex _ _ _ _ _ _ _ N]
      ring

theorem actual_scaled_QQ(p r:ℂ→Vec4)(q:ℂ→Mat4)(H:ActualQQ p r q)(m h:Vec4)
    (a i:Fin 4){t:ℝ}(T:0<t):
    (t:ℂ)*(leadQ q m h a i (I/2) t-leadQ q m h a i (-I/2) t)=
      -(leadP p m a t*(∑ b:Fin 4,leadR r m b t*leadQ q m h b i (I/2) t)):=
  actual_scaled_QQ_at p r q m h a i T (H t)

structure SourceAsymptotics(p r:ℂ→Vec4)(q:ℂ→Mat4)(m h A R:Vec4)(C D:Mat4):Prop where
  pLeading:∀a,Tendsto (leadP p m a) atTop (𝓝 (A a))
  rLeading:∀b,Tendsto (leadR r m b) atTop (𝓝 (R b))
  qUpper:∀a i,RawJet (fun u=>q u a i) (h i-m a) (C a i) (D a i) (I/2)
  qLower:∀a i,RawJet (fun u=>q u a i) (h i-m a) (C a i) (D a i) (-I/2)

theorem actual_exponent_row_on_ray(p r:ℂ→Vec4)(q:ℂ→Mat4)(H:RightRayQQ p r q)
    (m h A R:Vec4)(C D:Mat4)(B:SourceAsymptotics p r q m h A R C D)(a i:Fin 4):
    I*(h i-m a)*C a i= -A a*(∑b:Fin 4,R b*C b i):=by
  have L:Tendsto (fun t:ℝ=>(t:ℂ)*(leadQ q m h a i (I/2) t-leadQ q m h a i (-I/2) t))
      atTop (𝓝 (I*(h i-m a)*C a i)):=
    physical_half_difference _ _ _ _ (B.qUpper a i) (B.qLower a i)
  have U:∀b,Tendsto (leadQ q m h b i (I/2)) atTop (𝓝 (C b i)):=
    fun b=>shift_leading_of_jet _ _ _ _ _ (B.qUpper b i)
  have S:Tendsto (fun t:ℝ=>∑ b:Fin 4,leadR r m b t*leadQ q m h b i (I/2) t)
      atTop (𝓝 (∑b:Fin 4,R b*C b i)):=by
    have W:=fun b:Fin 4=>(B.rLeading b).mul (U b)
    simpa only [Fin.sum_univ_four] using (((W 0).add (W 1)).add (W 2)).add (W 3)
  have K:=((B.pLeading a).mul S).neg
  rw [neg_mul]
  apply tendsto_nhds_unique (L.congr' _) K
  filter_upwards [eventually_gt_atTop (0:ℝ),H] with t T J
  exact actual_scaled_QQ_at p r q m h a i T J

theorem actual_exponent_row(p r:ℂ→Vec4)(q:ℂ→Mat4)(H:ActualQQ p r q)
    (m h A R:Vec4)(C D:Mat4)(B:SourceAsymptotics p r q m h A R C D)(a i:Fin 4):
    I*(h i-m a)*C a i= -A a*(∑b:Fin 4,R b*C b i):=
  actual_exponent_row_on_ray p r q (.of_forall fun t=>H t) m h A R C D B a i

#print axioms actual_scaled_QQ
#print axioms actual_exponent_row
end AdS5CFT4.Perturbative.QSC.MixedQ
