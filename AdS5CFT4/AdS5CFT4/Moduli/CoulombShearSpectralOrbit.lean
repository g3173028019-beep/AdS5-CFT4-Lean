import AdS5CFT4.Moduli.CoulombShearSpectralLog
import AdS5CFT4.Moduli.CoulombThresholdDictionary
import AdS5CFT4.Localization.CommutingOrbitGram
noncomputable section
namespace AdS5CFT4.Moduli.CoulombShearSpectralOrbit
open Real Finset Filter Set MeasureTheory
open scoped Topology BigOperators Interval
open AdS5CFT4.Localization.CommutingOrbitGram
open CoulombShearSpectralLog (cut renCut actual_ren_limit inv_cont)
open CoulombThreshold (inverseT)
/-- Original finite-matrix scalar-Hessian root mass in same Cartesian
eigenvalue chart as the independently derived orbit Gram. -/
def heavyMass {n:ℕ}(g:ℝ)(x:V n)(p:Pair n):ℝ:=
 StaticForce.physicalMass g (fun a I=>x (a,I)) (lo p) (hi p)
theorem actual_root_mass {n:ℕ}{g:ℝ}(gp:0<g)(x:V n)(p:Pair n):heavyMass g x p=g*sqrt (dist2 x p):=by
 have E:massSq (displacement (fun a I=>x (a,I)) (lo p) (hi p))=dist2 x p:=by
   unfold massSq dist2 diff displacement
   apply sum_congr rfl;intro I _;ring
 rw [heavyMass,StaticForce.physical_mass_exact gp,E]
lemma root_pos {n:ℕ}{g:ℝ}(gp:0<g)(x:V n)(sep:∀p:Pair n,0<dist2 x p)(p:Pair n):0<heavyMass g x p:=by
 rw [actual_root_mass gp];exact mul_pos gp (sqrt_pos.mpr (sep p))
lemma actual_mass_sq {n:ℕ}{g:ℝ}(gp:0<g)(x:V n)(p:Pair n):(heavyMass g x p)^2=g^2*dist2 x p:=by
 rw [actual_root_mass gp,mul_pow,sq_sqrt (nonneg x p)]
/-- Every off-diagonal charge-one W multiplet once, independently
even for equal masses in the Gaussian approximation. -/
def spectrum {n:ℕ}(g:ℝ)(x:V n)(s:ℝ):ℝ:=∑p:Pair n,CoulombShearProca.multiplet (heavyMass g x p) s
def weight(m s:ℝ):ℝ:=32*π^2*CoulombShearProca.multiplet m s/s^3
def commonCut {n:ℕ}(g:ℝ)(x:V n)(R:ℝ):ℝ:=∫s in (0:ℝ)..R,32*π^2*spectrum g x s/s^3
lemma below_weight {m s:ℝ}(H:s≤4*m^2):weight m s=0:=by simp [weight,CoulombShearProca.exact_full_below H]
lemma above_weight {m s:ℝ}(mp:0<m)(H:4*m^2≤s):weight m s=inverseT (4*m^2) s/s:=by
 by_cases B:4*m^2<s
 · rw [weight,CoulombShearProca.exact_full_above B]
   unfold inverseT
   have sp:0<s:=(by positivity:0<4*m^2).trans B
   field_simp [sp.ne',pi_ne_zero] <;>ring
 · have E:s=4*m^2:=le_antisymm (le_of_not_gt B) H
   subst s
   rw [below_weight (m:=m) (s:=4*m^2) le_rfl]
   simp [inverseT,mp.ne']
lemma actual_root_common_cut {m R:ℝ}(mp:0<m)(Rge:4*m^2≤R):
 IntervalIntegrable (weight m) volume 0 R ∧ (∫s in (0:ℝ)..R,weight m s)=cut m R:=by
 let a:=4*m^2
 have ap:0<a:=by positivity
 have E0:EqOn (fun _:ℝ=>0) (weight m) (uIcc 0 a):=by
   rw [uIcc_of_le ap.le];intro s hs
   exact (below_weight hs.2).symm
 have I0:IntervalIntegrable (weight m) volume 0 a:=
   (intervalIntegrable_const (c:=0)).congr (E0.mono uIoc_subset_uIcc)
 have E1:EqOn (fun s=>inverseT a s/s) (weight m) (uIcc a R):=by
   rw [uIcc_of_le Rge];intro s hs
   exact (above_weight mp hs.1).symm
 have C:ContinuousOn (fun s=>inverseT a s/s) (uIcc a R):=by
   rw [uIcc_of_le Rge];intro s hs
   have sp:=ap.trans_le hs.1
   exact ((inv_cont a sp).div continuousAt_id sp.ne').continuousWithinAt
 have I1:IntervalIntegrable (weight m) volume a R:=C.intervalIntegrable.congr (E1.mono uIoc_subset_uIcc)
 have Z:(∫s in (0:ℝ)..a,weight m s)=0:=by
   rw [intervalIntegral.integral_congr E0.symm];simp
 have L:=intervalIntegral.integral_add_adjacent_intervals I0 I1
 rw [Z,zero_add] at L
 exact ⟨I0.trans I1,L.symm⟩
theorem actual_common_sum {n:ℕ}{g:ℝ}(gp:0<g)(x:V n)(sx:∀p:Pair n,0<dist2 x p)(R:ℝ)
 (Rge:∀p:Pair n,4*(heavyMass g x p)^2≤R):commonCut g x R=∑p:Pair n,cut (heavyMass g x p) R:=by
 have E(s:ℝ):32*π^2*spectrum g x s/s^3=∑p:Pair n,weight (heavyMass g x p) s:=by
   unfold spectrum weight;rw [mul_sum,sum_div]
 unfold commonCut
 simp_rw [E]
 rw [intervalIntegral.integral_finsetSum (fun p _=>(actual_root_common_cut (root_pos gp x sx p) (Rge p)).1)]
 apply sum_congr rfl;intro p _
 exact (actual_root_common_cut (root_pos gp x sx p) (Rge p)).2
private lemma finite_limit {ι:Type*}(s:Finset ι)(f:ι→ℝ→ℝ)(a:ι→ℝ)
 (H:∀i∈s,Tendsto (f i) atTop (𝓝 (a i))):Tendsto (fun R=>∑i∈s,f i R) atTop (𝓝 (∑i∈s,a i)):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp only [sum_empty];exact tendsto_const_nhds
 | @insert i s hs ih=>
   simp only [sum_insert hs]
   exact (H i (mem_insert_self _ _)).add (ih (fun j hj=>H j (mem_insert_of_mem hj)))
lemma log_mass_sum {n:ℕ}{g:ℝ}(gp:0<g)(x:V n)(sx:∀p:Pair n,0<dist2 x p):
 (∑p:Pair n,log ((heavyMass g x p)^2))=(Fintype.card (Pair n):ℝ)*log (g^2)+log (jacobian x):=by
 have J:log (jacobian x)=∑p:Pair n,log (dist2 x p):=by
   rw [jac_eq,log_prod (fun p _=>(sx p).ne')]
 have E(p:Pair n):log ((heavyMass g x p)^2)=log (g^2)+log (dist2 x p):=by
   rw [actual_mass_sq gp,log_mul (pow_ne_zero _ gp.ne') (sx p).ne']
 simp_rw [E,J,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
/-- Relative log of true physical six matrix unitary orbit volume
densities via Gaussian W spectral data at equal rank. -/
theorem actual_orbit_log_ratio {n:ℕ}{g:ℝ}(gp:0<g)(x y:V n)(sx:∀p:Pair n,0<dist2 x p)(sy:∀p:Pair n,0<dist2 y p):
 Tendsto (fun R=>commonCut g x R-commonCut g y R) atTop
   (𝓝 (log (sqrt (metric y).det)-log (sqrt (metric x).det))):=by
 rw [orbit_density,orbit_density]
 have H(p:Pair n):Tendsto (fun R=>cut (heavyMass g x p) R-cut (heavyMass g y p) R) atTop
     (𝓝 (log ((heavyMass g y p)^2)-log ((heavyMass g x p)^2))):=by
   have T:=(actual_ren_limit (root_pos gp x sx p)).sub (actual_ren_limit (root_pos gp y sy p))
   have L:-log ((heavyMass g x p)^2)- -log ((heavyMass g y p)^2)=log ((heavyMass g y p)^2)-log ((heavyMass g x p)^2):=by ring
   rw [L] at T
   exact T.congr (fun R=>by simp only [Pi.sub_apply,renCut];ring)
 have A:=finite_limit univ (fun (p:Pair n) R=>cut (heavyMass g x p) R-cut (heavyMass g y p) R)
    (fun p=>log ((heavyMass g y p)^2)-log ((heavyMass g x p)^2)) (fun p _=>H p)
 have B:(∑p:Pair n,(log ((heavyMass g y p)^2)-log ((heavyMass g x p)^2)))=log (jacobian y)-log (jacobian x):=by
   rw [sum_sub_distrib,log_mass_sum gp y sy,log_mass_sum gp x sx];ring
 rw [B] at A
 apply A.congr'
 have X:∀ᶠ R:ℝ in atTop,∀p:Pair n,4*(heavyMass g x p)^2<R:=eventually_all.mpr (fun p=>eventually_gt_atTop _)
 have Y:∀ᶠ R:ℝ in atTop,∀p:Pair n,4*(heavyMass g y p)^2<R:=eventually_all.mpr (fun p=>eventually_gt_atTop _)
 filter_upwards [X,Y] with R hx hy
 rw [actual_common_sum gp x sx R (fun p=>(hx p).le),actual_common_sum gp y sy R (fun p=>(hy p).le),sum_sub_distrib]
theorem actual_orbit_volume_ratio {n:ℕ}{g:ℝ}(gp:0<g)(x y:V n)(sx:∀p:Pair n,0<dist2 x p)(sy:∀p:Pair n,0<dist2 y p):
 Tendsto (fun R=>exp (-(commonCut g x R-commonCut g y R))) atTop
   (𝓝 (sqrt (metric x).det/sqrt (metric y).det)):=by
 have H:=(actual_orbit_log_ratio gp x y sx sy).neg
 have L:=continuous_exp.continuousAt.tendsto.comp H
 rw [orbit_density,orbit_density] at L ⊢
 have px:0<jacobian x:=by rw [jac_eq];exact prod_pos (fun p _=>sx p)
 have py:0<jacobian y:=by rw [jac_eq];exact prod_pos (fun p _=>sy p)
 have E:exp (-(log (jacobian y)-log (jacobian x)))=jacobian x/jacobian y:=by
   rw [neg_sub,exp_sub,exp_log px,exp_log py]
 rw [E] at L
 exact L
#print axioms actual_root_mass
#print axioms actual_common_sum
#print axioms actual_orbit_log_ratio
#print axioms actual_orbit_volume_ratio
end AdS5CFT4.Moduli.CoulombShearSpectralOrbit
