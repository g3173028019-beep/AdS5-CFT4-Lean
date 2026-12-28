import AdS5CFT4.Protected.NonextremalOneBridge
import AdS5CFT4.Protected.PlanarUnitOPE
import AdS5CFT4.Protected.Nonextremal334Dictionary

/-! The all-rank one-bridge Gaussian family has a controlled fixed-charge
large-N limit using the three actual external measured norms. Its leading
coefficient is independently the actual normalized LMRS S5/AdS5 tree
integral. This is a family of genuine nonextremal raw-trace leading
coefficients, not a claim about exact finite-N interacting correlators. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Real Filter
open AdS5CFT4.Protected.Witten.Contact
open AdS5CFT4.Protected.TraceSplit (normSq norm_limit norm_nonnegative tr)
open AdS5CFT4.Protected.ChiralKK AdS5CFT4.Protected.RoundFive
open AdS5CFT4.Protected.Nonextremal334 (t334 u334 v334 actual_polar_nulls actual_polar_pairs)
open scoped Topology

def fullNorm(N r q:ℕ):ℝ:=sqrt (normSq N (r+1)*normSq N (q+1)*normSq N (r+q))
def unitCoefficient(N r q:ℕ):ℝ:=(generalizedCoefficient N r q).re/fullNorm N r q

theorem actual_unit{N r q:ℕ}(hr:0<r)(hq:0<q):
 unitCoefficient N r q=((r:ℝ)+1)*((q:ℝ)+1)*normSq N (r+q)/fullNorm N r q:=by
 unfold unitCoefficient
 rw [exact_one_bridge hr hq]
 have E:((r:ℂ)+1)*((q:ℂ)+1)=((((r:ℝ)+1)*((q:ℝ)+1):ℝ):ℂ):=by push_cast;rfl
 rw [E,Complex.re_ofReal_mul]
 rfl

lemma norm_factor(N r q:ℕ):
 sqrt (normSq N (r+1)/(N:ℝ)^(r+1)*(normSq N (q+1)/(N:ℝ)^(q+1))*(normSq N (r+q)/(N:ℝ)^(r+q)))=
 fullNorm N r q/(N:ℝ)^(r+q+1):=by
 rw [div_mul_div_comm,div_mul_div_comm]
 rw [show (N:ℝ)^(r+1)*(N:ℝ)^(q+1)*(N:ℝ)^(r+q)=((N:ℝ)^(r+q+1))^2 by
  rw [←pow_add,←pow_add,←pow_mul];congr 1;omega]
 rw [sqrt_div' _ (sq_nonneg _),sqrt_sq (by positivity)]
 rfl

theorem planar_limit{r q:ℕ}(hr:0<r)(hq:0<q):
 Tendsto (fun N:ℕ=>(N:ℝ)*unitCoefficient N r q) atTop (𝓝 (sqrt (((r:ℝ)+1)*((q:ℝ)+1)*(r+q)))):=by
 let c:ℝ:=((r:ℝ)+1)*((q:ℝ)+1)*(r+q)
 have h0:0<c:=by unfold c;positivity
 have F:=((norm_limit (r+1) (by omega)).mul (norm_limit (q+1) (by omega))).mul (norm_limit (r+q) (by omega))
 have G:Tendsto (fun N:ℕ=>fullNorm N r q/(N:ℝ)^(r+q+1)) atTop (𝓝 (sqrt c)):=by
  simpa only [Function.comp_def,norm_factor,Nat.cast_add,Nat.cast_one,c] using ((continuous_sqrt.tendsto _).comp F)
 have H:Tendsto (fun N:ℕ=>((r:ℝ)+1)*((q:ℝ)+1)*(normSq N (r+q)/(N:ℝ)^(r+q))) atTop (𝓝 c):=by
  simpa [c,Nat.cast_add] using ((norm_limit (r+q) (by omega)).const_mul (((r:ℝ)+1)*((q:ℝ)+1)))
 have h:=H.div G (sqrt_pos.2 h0).ne'
 rw [show c/sqrt c=sqrt c by rw [div_eq_iff (sqrt_pos.2 h0).ne',mul_self_sqrt h0.le]] at h
 apply h.congr'
 filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
 have hn:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
 rw [actual_unit hr hq]
 by_cases hz:fullNorm N r q=0
 · simp [hz]
 · simp only [Pi.div_apply]
   rw [show (N:ℝ)^(r+q+1)=(N:ℝ)^(r+q)*(N:ℝ) by rw [pow_succ]]
   field_simp [hn,hz] <;>ring

def charges(r q:ℕ)(hr:0<r)(hq:0<q):Charges:=⟨1,q,r,by norm_num,hq,hr⟩

theorem actual_bulk{N r q:ℕ}(hN:0<N)(hr:0<r)(hq:0<q)
 {x y w:AdS5CFT4.Protected.Witten.E4}(hxy:x≠y)(hyw:y≠w)(hxw:x≠w):
 unitWitten N (charges r q hr hq) t334 u334 v334 x y w=
 ((sqrt (((r:ℝ)+1)*((q:ℝ)+1)*(r+q))/N*angularShape (charges r q hr hq).data x y w:ℝ):ℂ):=by
 obtain ⟨ht,hu,hv⟩:=actual_polar_nulls
 obtain ⟨H1,H2,H3⟩:=actual_polar_pairs
 rw [normalized_all hN _ _ _ _ ht hu hv hxy hyw hxw]
 unfold tensorInvariant
 rw [H1,H2,H3]
 simp only [one_pow,mul_one]
 unfold sites charges Charges.k₁ Charges.k₂ Charges.k₃
 push_cast;ring_nf

#print axioms actual_unit
#print axioms planar_limit
#print axioms actual_bulk
end AdS5CFT4.Protected.OneBridge
