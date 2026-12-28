import AdS5CFT4.Protected.GlobalQuarticShapeL1
import AdS5CFT4.Protected.GlobalQuarticContactChart
import AdS5CFT4.Protected.GlobalQuarticContactAngularLimit
/-! Actual projective D contact reduction at V=1. Integrate the
third length by the original real Feynman beta integral, then change
positive pair coordinates with the independently proved simplex
Jacobian. The remaining radial ray-to-interval change is the
original real contact map. All Fubini steps use measured L1. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalQuartic.ContactLog
open Real MeasureTheory Set Filter
open AdS5CFT4.Protected.Witten.Contact AdS5CFT4.Protected.Witten.Contact.Four
open AdS5CFT4.Protected.Witten.Contact.Four.Mellin
open scoped Interval

def pairKernel(n:ℕ)(U:ℝ)(p:Pair):ℝ:=
 p.1^n*p.2^n/((p.1+p.2+U*p.1*p.2)^(n+1)*(1+p.1+p.2)^(n+1))
def rayKernel(n:ℕ)(a s:ℝ):ℝ:=s^n/((1+s)^(n+1)*(1+a*s)^(n+1))

def reorder:Pair×ℝ≃ᵐ Shape:=MeasurableEquiv.prodAssoc.trans
 (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.prodComm)
lemma reorder_apply(p:Pair)(z:ℝ):reorder (p,z)=(p.1,(z,p.2)):=rfl
lemma reorder_preserving:MeasurePreserving reorder (pairs.prod rayMeasure) triples:=by
 unfold reorder pairs triples
 exact (measurePreserving_prodAssoc rayMeasure rayMeasure rayMeasure).trans
   ((MeasurePreserving.id rayMeasure).prod (Measure.measurePreserving_swap (μ:=rayMeasure) (ν:=rayMeasure)))

lemma rpow_succ(n:ℕ)(x:ℝ):x^((n:ℝ)+1)=x^(n+1):=by rw [←Nat.cast_one,←Nat.cast_add,Real.rpow_natCast]

theorem actual_z_beta(n:ℕ){U:ℝ}(hU:0<U){p:Pair}(hp:p∈Target):
 (∫z,shape ((n:ℝ)+1) U 1 (reorder (p,z)) ∂rayMeasure)=
 beta ((n:ℝ)+1) ((n:ℝ)+1)*pairKernel n U p:=by
 let A:=p.1+p.2+U*p.1*p.2
 let B:=1+p.1+p.2
 have p0:0<p.1:=hp.1
 have p1:0<p.2:=hp.2
 have A0:0<A:=by dsimp [A];positivity
 have B0:0<B:=by dsimp [B];positivity
 have E:(fun z=>shape ((n:ℝ)+1) U 1 (reorder (p,z)))=
     fun z=>p.1^n*p.2^n*mixedDen A B ((n:ℝ)+1) ((n:ℝ)+1) z:=by
   funext z
   rw [reorder_apply]
   unfold shape Q mixedDen
   dsimp only [Prod.fst,Prod.snd]
   rw [show (n:ℝ)+1-1=n by ring,Real.rpow_natCast,Real.rpow_natCast,Real.rpow_natCast,
     show U*p.2*p.1+1*p.2+p.2*z+p.1*z+p.1+z=A+z*B by dsimp [A,B];ring,
     show -2*((n:ℝ)+1)= -((n+1)+(n+1)) by ring]
   ring
 rw [E,integral_const_mul,feynman A0 B0 (by positivity) (by positivity)]
 rw [Real.rpow_neg A0.le,Real.rpow_neg B0.le,rpow_succ,rpow_succ]
 rw [show pairKernel n U p=p.1^n*p.2^n/(A^(n+1)*B^(n+1)) from rfl,div_eq_mul_inv,mul_inv_rev]
 ring

/-- The actual measured three-parameter contact becomes the pair
integral, with the true constant β(p,p). -/
theorem pair_reduction(n:ℕ){U:ℝ}(hU:0<U):
 Integrable (pairKernel n U) pairs ∧
 profile ((n:ℝ)+1) U 1=beta ((n:ℝ)+1) ((n:ℝ)+1)*(∫p,pairKernel n U p ∂pairs):=by
 have I:=actual_shape_L1 (show 0<(n:ℝ)+1 by positivity) hU (by norm_num:0<(1:ℝ))
 let f:=Function.uncurry (fun p z=>shape ((n:ℝ)+1) U 1 (reorder (p,z)))
 have J:Integrable f (pairs.prod rayMeasure):=(reorder_preserving.integrable_comp_emb reorder.measurableEmbedding).2 I
 have K: (fun p=>∫z,f (p,z) ∂rayMeasure)=ᵐ[pairs]
    (fun p=>beta ((n:ℝ)+1) ((n:ℝ)+1)*pairKernel n U p):=by
   filter_upwards [uv_positive] with p hp
   exact actual_z_beta n hU hp
 let C:=beta ((n:ℝ)+1) ((n:ℝ)+1)
 have C0:0<C:=beta_pos (by positivity) (by positivity)
 have K0:Integrable (fun p=>C*pairKernel n U p) pairs:=J.integral_prod_left.congr K
 constructor
 · apply (K0.const_mul C⁻¹).congr
   filter_upwards with p
   rw [←mul_assoc,inv_mul_cancel₀ C0.ne',one_mul]
 · unfold profile
   rw [←reorder_preserving.integral_comp' (shape ((n:ℝ)+1) U 1)]
   change (∫q,f q ∂(pairs.prod rayMeasure))=_
   rw [integral_prod _ J,integral_congr_ae K,integral_const_mul]

/-- Pointwise **actual** Jacobian multiplies the positive pair
kernel into its independent angular and radial pieces. -/
theorem true_chart_factor(n:ℕ)(U:ℝ){p:Pair}(hp:p∈Domain):
 p.2*pairKernel n U (chart p)=angularWeight n p.1*rayKernel n (angularParam U p.1) p.2:=by
 have H:p.2≠0:=hp.2.ne'
 unfold chart pairKernel angularWeight rayKernel angularParam
 dsimp only [Prod.fst,Prod.snd]
 rw [show p.1*p.2+(1-p.1)*p.2+U*(p.1*p.2)*((1-p.1)*p.2)=p.2*(1+U*p.1*(1-p.1)*p.2) by ring,
   show 1+p.1*p.2+(1-p.1)*p.2=1+p.2 by ring,mul_pow,mul_pow,mul_pow,pow_succ p.2 n]
 by_cases H1:1+U*p.1*(1-p.1)*p.2=0
 · simp [H1]
 · field_simp [H,H1] <;>ring

/-- Literal old real ray-to-interval Jacobian, now applied to the
selected zero-balanced logarithmic radial kernel. -/
theorem ray_elem(n:ℕ){a:ℝ}(ha:0<a):
 (∫s,rayKernel n a s ∂rayMeasure)=elem n a:=by
 have E:=integral_image_eq_integral_abs_deriv_smul (s:=Ioo (0:ℝ) 1) (f:=toRay) measurableSet_Ioo
     (fun x hx=>(toRay_deriv hx).hasDerivWithinAt) toRay_inj (rayKernel n a)
 rw [toRay_image] at E
 change (∫s in Ioi (0:ℝ),rayKernel n a s)=_
 rw [E]
 calc _=∫t in Ioo (0:ℝ) 1,kernel n a t:=by
       apply setIntegral_congr_fun measurableSet_Ioo
       intro t ht
       have H:0<1-t:=sub_pos.mpr ht.2
       have D:=den_pos ha ⟨ht.1.le,ht.2.le⟩
       change |1/(1-t)^2| * rayKernel n a (toRay t)=_
       rw [abs_of_nonneg (by positivity : 0≤1/(1-t)^2)]
       unfold rayKernel toRay kernel q
       rw [show 1+t/(1-t)=1/(1-t) by field_simp [H.ne'];ring,
         show 1+a*(t/(1-t))=den a t/(1-t) by unfold den;field_simp [H.ne'] <;>ring,
         div_pow,div_pow,div_pow,div_pow,mul_pow,pow_succ (1-t) n,pow_succ (den a t) n]
       field_simp [H.ne',D.ne'] <;>ring
      _=_:=by unfold elem;rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]

/-- Full actual contact reduction to the compact angular integral.
No contour or endpoint asymptotic has been used in this identity. -/
theorem physical_angular_reduction(n:ℕ){U:ℝ}(hU:U∈Ioo (0:ℝ) 1):
 profile ((n:ℝ)+1) U 1=beta ((n:ℝ)+1) ((n:ℝ)+1)*angularIntegral n U:=by
 obtain ⟨P,H⟩:=pair_reduction n hU.1
 rw [H,actual_chart_change]
 have J:=actual_chart_L1 (pairKernel n U) P
 have E:(fun p=>p.2*pairKernel n U (chart p))=ᵐ[compactPairs]
   (Function.uncurry (fun t s=>angularWeight n t*rayKernel n (angularParam U t) s)):=by
   filter_upwards [compactPairs_ae] with p hp
   exact true_chart_factor n U hp
 rw [integral_congr_ae E]
 have K:=J.congr E
 unfold compactPairs at K
 rw [compactPairs,integral_prod _ K]
 unfold angularIntegral
 congr 1
 apply integral_congr_ae
 filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
 simp only [Function.uncurry]
 rw [integral_const_mul,ray_elem n (param_bounds hU ht).1]

#print axioms actual_z_beta
#print axioms pair_reduction
#print axioms true_chart_factor
#print axioms ray_elem
#print axioms physical_angular_reduction
end AdS5CFT4.Protected.GlobalQuartic.ContactLog
