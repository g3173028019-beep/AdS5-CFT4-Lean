import AdS5CFT4.Protected.InternalG3TauSourceShape
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
/-! Actual local extremal source flux at the long insertion.
The bounded support test is separated from both short source
positions; dominated convergence is performed on the *scaled*
boundary Euclidean measure. This is not the full Witten
amplitude or the complete IIB cubic coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.InternalG3Tau.ExtremeSource
open Real MeasureTheory Filter Set
open scoped Topology

def testValue(q:ℕ)(x y w:E4)(chi:E4→ℝ):ℝ:=
 chi w*short q 0 w x*short 4 0 w y
lemma test_bound(q:ℕ){e B:ℝ}(he:0<e)(x y w:E4)(chi:E4→ℝ)(bd:∀X,|chi X|≤B)
 (supp:∀X,chi X≠0→ e≤dist X x^2∧e≤dist X y^2){z:ℝ}(hz:0<z)(v:E4):
 |test q x y w chi z v|≤B*(e^q)⁻¹*(e^4)⁻¹:=by
 have hB:0≤B:=(abs_nonneg _).trans (bd w)
 by_cases H:chi (moved z w v)=0
 · simp [test,H];positivity
 · obtain ⟨A,C⟩:=supp _ H
   have J(d:ℕ)(a:E4)(S:e≤dist (moved z w v) a^2):short d z (moved z w v) a≤(e^d)⁻¹:=by
     unfold short
     simpa only [one_div] using one_div_le_one_div_of_le (pow_pos he d)
        (pow_le_pow_left₀ he.le (by linarith [sq_nonneg z]:e≤dist (moved z w v) a^2+z^2) d)
   unfold test
   rw [abs_mul,abs_mul,abs_of_pos (short_pos q hz ..),abs_of_pos (short_pos 4 hz ..)]
   exact mul_le_mul (mul_le_mul (bd _) (J q x A) (short_pos q hz ..).le hB)
     (J 4 y C) (short_pos 4 hz ..).le (by positivity)

lemma weight_bound(q:ℕ)(z:ℝ)(hz:0<z)(x y w v:E4):
 |weight q x y w z v|≤2*((q:ℝ)+4):=by
 have M:(0:ℝ)≤(1+‖v‖^2)⁻¹∧(1+‖v‖^2)⁻¹≤1:=by
   constructor
   · positivity
   · rw [←one_div]
     exact (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg ‖v‖])
 let a:=1-2*(1+‖v‖^2)⁻¹
 let b:=1-2*frac z (moved z w v) x
 let c:=1-2*frac z (moved z w v) y
 have A:-1≤a∧a≤1:=by unfold a;constructor <;>linarith [M.1,M.2]
 have B:-1≤b∧b≤1:=by unfold b;constructor <;>linarith [(frac_bounds hz (moved z w v) x).1,(frac_bounds hz (moved z w v) x).2]
 have C:-1≤c∧c≤1:=by unfold c;constructor <;>linarith [(frac_bounds hz (moved z w v) y).1,(frac_bounds hz (moved z w v) y).2]
 have P:(0:ℝ)≤(q:ℝ)+4:=by positivity
 have Q:(0:ℝ)≤(q:ℝ):=by positivity
 have X:-(q+4:ℝ)≤((q:ℝ)+4)*a∧((q:ℝ)+4)*a≤q+4:=by
   constructor
   · simpa using mul_le_mul_of_nonneg_left A.1 P
   · simpa using mul_le_mul_of_nonneg_left A.2 P
 have Y:-(q:ℝ)≤(q:ℝ)*b∧(q:ℝ)*b≤q:=by
   constructor
   · simpa using mul_le_mul_of_nonneg_left B.1 Q
   · simpa using mul_le_mul_of_nonneg_left B.2 Q
 change |((q+4:ℕ):ℝ)*a+(q:ℝ)*b-4*c|≤_
 push_cast
 exact abs_le.mpr ⟨by linarith [X.1,Y.1,C.2],by linarith [X.2,Y.2,C.1]⟩

lemma moved_cont(w v:E4):Continuous (fun z:ℝ=>moved z w v):=by unfold moved;fun_prop
lemma moved_den_ne(w v x:E4)(hx:w≠x):
 dist (moved 0 w v) x^2+0^2≠0:=by simp [moved,hx]
lemma moved_frac_cont(w v x:E4)(hx:w≠x):
 ContinuousAt (fun z:ℝ=>frac z (moved z w v) x) 0:=by
 unfold frac
 have C:Continuous (fun z:ℝ=>dist (moved z w v) x^2+z^2):=by unfold moved;fun_prop
 exact (by fun_prop:ContinuousAt (fun z:ℝ=>z^2) 0).div C.continuousAt (moved_den_ne w v x hx)
lemma moved_short_cont(d:ℕ)(w v x:E4)(hx:w≠x):
 ContinuousAt (fun z:ℝ=>short d z (moved z w v) x) 0:=by
 unfold short
 have C:Continuous (fun z:ℝ=>dist (moved z w v) x^2+z^2):=by unfold moved;fun_prop
 exact (C.continuousAt.pow d).inv₀ (pow_ne_zero _ (moved_den_ne w v x hx))

lemma test_limit(q:ℕ)(x y w v:E4)(chi:E4→ℝ)(hc:ContinuousAt chi w)(hx:w≠x)(hy:w≠y):
 Tendsto (fun z=>test q x y w chi z v) (𝓝[>] 0) (𝓝 (testValue q x y w chi)):=by
 have M:Tendsto (fun z:ℝ=>moved z w v) (𝓝 0) (𝓝 w):=by
   simpa [moved] using ((moved_cont w v).continuousAt (x:=0)).tendsto
 have A:=hc.tendsto.comp M
 have C:=(A.mul (moved_short_cont q w v x hx).tendsto).mul (moved_short_cont 4 w v y hy).tendsto
 simpa [test,testValue,moved,Function.comp_def,Pi.mul_apply] using C.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

lemma weight_limit(q:ℕ)(x y w v:E4)(hx:w≠x)(hy:w≠y):
 Tendsto (fun z=>weight q x y w z v) (𝓝[>] 0)
  (𝓝 (2*(q:ℝ)-2*((q+4:ℕ):ℝ)*(1+‖v‖^2)⁻¹)):=by
 have A:=moved_frac_cont w v x hx
 have B:=moved_frac_cont w v y hy
 have C:ContinuousAt (fun z:ℝ=>weight q x y w z v) 0:=by
   unfold weight
   fun_prop
 have E:weight q x y w 0 v=2*(q:ℝ)-2*((q+4:ℕ):ℝ)*(1+‖v‖^2)⁻¹:=by
   simp [weight,frac,moved]
   ring
 rw [←E]
 exact C.tendsto.mono_left nhdsWithin_le_nhds


#print axioms weight_bound
#print axioms test_limit
end AdS5CFT4.Protected.InternalG3Tau.ExtremeSource
