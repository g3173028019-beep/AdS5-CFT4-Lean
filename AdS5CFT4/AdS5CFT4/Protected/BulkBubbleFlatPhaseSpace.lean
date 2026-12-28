import AdS5CFT4.Protected.BulkBubbleAdS5Spectrum
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The actual massive flat-space two-particle phase-space density
from the discrete AdS5 scalar bubble. Use the genuine scalar KG
mass squared ∆(∆−4)/L², not simply ∆²/L². Local level-density
limit, NOT a theorem of weak convergence of the whole measures.
The original Lorentz invariant two-particle normalization/coarea
prescription is the physical input; angular area and energy
Jacobian are measured independently below. -/
noncomputable section
namespace AdS5CFT4.Protected.BulkBubbleAdS5
open Real Filter Set MeasureTheory Metric
open scoped Topology ENNReal

def massSq (L d:ℝ):ℝ:=d*(d-4)/L^2
def spacing (L a b:ℝ)(n:ℕ):ℝ:=massSq L (a+b+2*(n+1))-massSq L (a+b+2*n)
def scaledRead (e a b t:ℝ):ℝ:=
 (t+e)*(a+t-e)*(b+t-e)*(a+b+t-3*e)/(8*π^2*(a+b+2*t-e)^2*(a+b+2*t-3*e))
def triangle (E a b:ℝ):ℝ:=(E^2-a^2-b^2)^2-4*a^2*b^2

theorem actual_mass_spacing (L a b:ℝ)(hL:0<L)(n:ℕ):
 spacing L a b n=4*(a+b+2*n-1)/L^2:=by
 unfold spacing massSq
 push_cast
 field_simp [hL.ne'] <;> ring

theorem actual_scaled_read (L a b:ℝ)(hL:0<L)(ha:2≤a)(hb:2≤b)(n:ℕ):
 (weight a b n/L^3)/spacing L a b n=scaledRead (1/L) (a/L) (b/L) ((n:ℝ)/L):=by
 have hn:(0:ℝ)≤n:=Nat.cast_nonneg n
 have D:a+b+2*(n:ℝ)-1≠0:=by linarith
 have E:a+b+2*(n:ℝ)-3≠0:=by linarith
 rw [actual_mass_spacing L a b hL n]
 unfold weight packet scaledRead
 rw [show a/L+b/L+2*((n:ℝ)/L)-1/L=(a+b+2*(n:ℝ)-1)/L by ring,
     show a/L+b/L+2*((n:ℝ)/L)-3*(1/L)=(a+b+2*(n:ℝ)-3)/L by ring]
 field_simp [hL.ne',D,E,Real.pi_ne_zero] <;> ring

theorem reader_zero (a b t:ℝ)(H:a+b+2*t≠0):scaledRead 0 a b t=triangle (a+b+2*t) a b/(128*π^2*(a+b+2*t)^3):=by
 unfold scaledRead triangle
 simp only [mul_zero,add_zero,sub_zero]
 field_simp [H,Real.pi_ne_zero] <;> ring

theorem actual_local_density_limit {ι:Type*}{l:Filter ι}(L a b:ι→ℝ)(n:ι→ℕ)(ma mb t:ℝ)
 (ha:0≤ma)(hb:0≤mb)(ht:0<t)
 (HL:Tendsto (fun i=>1/L i) l (𝓝 0))
 (HA:Tendsto (fun i=>a i/L i) l (𝓝 ma))
 (HB:Tendsto (fun i=>b i/L i) l (𝓝 mb))
 (HN:Tendsto (fun i=>(n i:ℝ)/L i) l (𝓝 t))
 (HP:∀ᶠ i in l,0<L i ∧ 2≤a i ∧ 2≤b i):
 Tendsto (fun i=>(weight (a i) (b i) (n i)/L i^3)/spacing (L i) (a i) (b i) (n i)) l
 (𝓝 (triangle (ma+mb+2*t) ma mb/(128*π^2*(ma+mb+2*t)^3))):=by
 let F:ℝ×ℝ×ℝ×ℝ→ℝ:=fun p=>scaledRead p.1 p.2.1 p.2.2.1 p.2.2.2
 have E:0<ma+mb+2*t:=by linarith
 have C:ContinuousAt F (0,ma,mb,t):=by
   unfold F scaledRead
   fun_prop (disch:=simp <;> positivity)
 have J:=C.tendsto.comp (HL.prodMk_nhds (HA.prodMk_nhds (HB.prodMk_nhds HN)))
 change Tendsto (fun i=>scaledRead (1/L i) (a i/L i) (b i/L i) ((n i:ℝ)/L i)) l (𝓝 (scaledRead 0 ma mb t)) at J
 rw [reader_zero ma mb t E.ne'] at J
 apply J.congr'
 filter_upwards [HP] with i hi
 exact (actual_scaled_read (L i) (a i) (b i) hi.1 hi.2.1 hi.2.2 (n i)).symm

abbrev E4:=EuclideanSpace ℝ (Fin 4)
def area3:ℝ:=((volume:Measure E4).toSphere).real univ
theorem measured_sphere:area3=2*π^2:=by
 rw [area3,Measure.toSphere_real_apply_univ,show Module.finrank ℝ E4=4 by simp [E4]]
 unfold Measure.real
 rw [InnerProductSpace.volume_ball_of_dim_even (k:=2) (show Module.finrank ℝ E4=2*2 by simp [E4]) _ _]
 norm_num [Nat.factorial,ENNReal.toReal_ofReal (by positivity:0≤π^2/2)] <;> ring

def energy (m k:ℝ):ℝ:=sqrt (m^2+k^2)
def total (a b k:ℝ):ℝ:=energy a k+energy b k
lemma energy_pos (m k:ℝ)(hk:0<k):0<energy m k:=by unfold energy;positivity
lemma energy_jet (m k:ℝ)(hk:0<k):HasDerivAt (energy m) (k/energy m k) k:=by
 have H:HasDerivAt (fun x:ℝ=>m^2+x^2) (2*k) k := by
   convert ((hasDerivAt_id k).pow 2).const_add (m^2) using 1 <;> simp <;> ring
 have P:0<m^2+k^2:=by positivity
 have J:=H.sqrt P.ne'
 convert J using 1
 · rfl
 · unfold energy
   field_simp [(Real.sqrt_pos.2 P).ne'] <;> ring
lemma total_jet (a b k:ℝ)(hk:0<k):HasDerivAt (total a b) (k*total a b k/(energy a k*energy b k)) k:=by
 convert (energy_jet a k hk).add (energy_jet b k hk) using 1
 · rfl
 · unfold total
   field_simp [(energy_pos a k hk).ne',(energy_pos b k hk).ne'] <;> ring
/-- Original CM two-body invariant measure: integrate the spatial
conservation delta to remove the second momentum, then use the
positive energy coarea Jacobian. The (2π)^5 conservation factor
and two d⁴p/((2π)^4·2E) measures are the stated physical input. -/
def phaseSpace (a b k:ℝ):ℝ:= (2*π)^5/(2*π)^8*area3*k^3/(4*energy a k*energy b k*deriv (total a b) k)
theorem actual_phase (a b k:ℝ)(hk:0<k):phaseSpace a b k=k^2/(16*π*total a b k):=by
 have H:0<total a b k:=add_pos (energy_pos a k hk) (energy_pos b k hk)
 unfold phaseSpace
 rw [measured_sphere,(total_jet a b k hk).deriv]
 field_simp [hk.ne',H.ne',(energy_pos a k hk).ne',(energy_pos b k hk).ne',Real.pi_ne_zero] <;> ring
lemma actual_triangle (a b k:ℝ):triangle (total a b k) a b=4*(total a b k)^2*k^2:=by
 have A:a^2=energy a k^2-k^2:=by unfold energy;rw [Real.sq_sqrt (by positivity)];ring
 have B:b^2=energy b k^2-k^2:=by unfold energy;rw [Real.sq_sqrt (by positivity)];ring
 unfold triangle
 rw [A,B]
 unfold total
 ring

theorem actual_cut_match (a b k:ℝ)(ha:0≤a)(hb:0≤b)(hk:0<k):
 let t:=(total a b k-a-b)/2
 0<t ∧ scaledRead 0 a b t=phaseSpace a b k/(2*π):=by
 dsimp only
 have K:0<k^2:=pow_pos hk 2
 have A:a<energy a k:=by unfold energy; exact Real.lt_sqrt_of_sq_lt (by linarith)
 have B:b<energy b k:=by unfold energy; exact Real.lt_sqrt_of_sq_lt (by linarith)
 have H:0<total a b k:=add_pos (energy_pos a k hk) (energy_pos b k hk)
 constructor
 · unfold total;linarith
 · have J:a+b+2*((total a b k-a-b)/2)=total a b k:=by ring
   rw [reader_zero a b _ (by rw [J];exact H.ne'),J,actual_triangle,actual_phase a b k hk]
   field_simp [H.ne',Real.pi_ne_zero] <;> ring
#print axioms actual_scaled_read
#print axioms actual_local_density_limit
#print axioms measured_sphere
#print axioms actual_phase
#print axioms actual_cut_match
end AdS5CFT4.Protected.BulkBubbleAdS5
