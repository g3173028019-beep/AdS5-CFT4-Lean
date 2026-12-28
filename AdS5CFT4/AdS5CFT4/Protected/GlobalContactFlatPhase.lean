import AdS5CFT4.Protected.GlobalBubbleScalarPrimaryContact
import AdS5CFT4.Protected.BulkBubbleFlatPhaseSpace
import Mathlib.Algebra.MvPolynomial.PDeriv

noncomputable section
namespace AdS5CFT4.Protected.GlobalContactFlatPhase
open Real MeasureTheory Metric Set Filter MvPolynomial
open AdS5CFT4.Protected.BulkBubbleAdS5
open AdS5CFT4.Protected.GlobalBubbleContact
open scoped Topology

abbrev Q:=MvPolynomial (Fin 4) ℝ
def source : Q:=∑ i:Fin 4,X i
def flatVertex(g:ℝ):Q:=C (-g/24)*source^4
lemma source_jet(i:Fin 4):pderiv i source=1:=by simp [source,pderiv_X,Pi.single_apply]
/-- Four independent plane-wave insertions in −g φ⁴/4!. -/
theorem actual_flat_vertex(g:ℝ):pderiv 0 (pderiv 1 (pderiv 2 (pderiv 3 (flatVertex g))))=C (-g):=by
 simp only [flatVertex,pderiv_C_mul,pderiv_pow,source_jet,mul_one,pderiv_mul,pderiv_C,Derivation.map_natCast,zero_mul,zero_add]
 norm_num
 rw [← map_ofNat (C : ℝ →+* Q) 24, ← map_mul, ← map_neg]
 congr 1
 ring

abbrev Sphere3:=Metric.sphere (0:E4) 1
def μ:Measure Sphere3:=(volume:Measure E4).toSphere
local instance:IsFiniteMeasure μ:=inferInstanceAs (IsFiniteMeasure ((volume:Measure E4).toSphere))
lemma area_pos:0<area3:=by rw [measured_sphere];positivity
def unitS:Sphere3→ℝ:=fun _=>1/Real.sqrt area3

theorem actual_s_norm:(∫v,unitS v^2 ∂μ)=1:=by
 unfold unitS
 rw [integral_const,smul_eq_mul]
 change area3*(1/Real.sqrt area3)^2=1
 rw [div_pow,Real.sq_sqrt area_pos.le]
 field_simp [area_pos.ne']

/-- Actual CM angular scattering operator from constant invariant
amplitude −g; the factor 1/2 is the identical two-particle quotient
of the previously measured full ordered-pair phase space. -/
def bornOp(m k g:ℝ)(f:Sphere3→ℝ)(_v:Sphere3):ℝ:=
 phaseSpace m m k/(2*area3)*(∫w,(-g)*f w ∂μ)
def eig(m k g:ℝ):ℝ:= -g*phaseSpace m m k/2

theorem actual_s_wave(m k g:ℝ)(v:Sphere3):bornOp m k g unitS v=eig m k g*unitS v:=by
 unfold bornOp eig unitS
 rw [integral_const,smul_eq_mul]
 change phaseSpace m m k/(2*area3)*(area3*((-g)*(1/Real.sqrt area3)))=_
 field_simp [area_pos.ne',(Real.sqrt_pos.2 area_pos).ne'] <;>ring

theorem all_mean_zero(m k g:ℝ)(f:Sphere3→ℝ)(H:(∫w,f w ∂μ)=0)(v:Sphere3):bornOp m k g f v=0:=by
 unfold bornOp;rw [integral_const_mul,H,mul_zero,mul_zero]

/-- Exact real first jet; phase coefficient is not guessed from AdS.
Usual real Born T and S=1+iT, phase convention S₀=e^(2iδ₀). -/
def phase(m k g:ℝ):ℝ:= -g*phaseSpace m m k/4
def bornS(m k g:ℝ):ℂ:=1+Complex.I*(eig m k g:ℂ)
def phaseS(m k g:ℝ):ℂ:=Complex.exp (2*Complex.I*(phase m k g:ℂ))

theorem born_jet(m k:ℝ):HasDerivAt (bornS m k) (-Complex.I*(phaseSpace m m k:ℂ)/2) 0:=by
 have H:=(((hasDerivAt_id' (0:ℝ)).const_mul (-(phaseSpace m m k)/2)).ofReal_comp.const_mul Complex.I).const_add 1
 convert H using 1
 · funext g;unfold bornS eig;push_cast;ring
 · simp;ring

theorem phase_jet(m k:ℝ):HasDerivAt (phaseS m k) (-Complex.I*(phaseSpace m m k:ℂ)/2) 0:=by
 have H:=(((hasDerivAt_id' (0:ℝ)).const_mul (-(phaseSpace m m k)/4)).ofReal_comp.const_mul (2*Complex.I)).cexp
 convert H using 1
 · funext g;unfold phaseS phase;congr 1;push_cast;ring
 · simp;ring

def scaledDen(L d:ℝ)(n:ℕ):ℝ:=d/L+d/L+2*((n:ℝ)/L)-2*(1/L)
def ratio(L d:ℝ)(n:ℕ):ℝ:=1+(1/L)/scaledDen L d n

theorem actual_energy_density_relation(L d g:ℝ)(n:ℕ)(H:0<L)(D:2≤d):
 value L d g n=g*((weight d d n/L^3)/spacing L d d n)*ratio L d n:=by
 have A:0≤(n:ℝ):=Nat.cast_nonneg n
 have P:d+d+2*(n:ℝ)-1≠0:=by linarith
 have Q:d+d+2*(n:ℝ)-2≠0:=by linarith
 have E:scaledDen L d n=(d+d+2*(n:ℝ)-2)/L:=by unfold scaledDen;ring
 rw [value,actual_mass_spacing L d d H n,ratio,E,energyDim]
 let z := d+d+2*(n:ℝ)-2
 have Z : z ≠ 0 := Q
 have Z1 : z+1 ≠ 0 := by dsimp [z]; linarith
 have T : d+d+2*(n:ℝ)-1=z+1 := by dsimp [z]; ring
 rw [T]
 change g*weight d d n/(4*L*z)=g*((weight d d n/L^3)/(4*(z+1)/L^2))*(1+(1/L)/(z/L))
 field_simp [H.ne',Z,Z1] <;>ring

theorem actual_flat_limit {ι:Type*}{l:Filter ι}(L d:ι→ℝ)(n:ι→ℕ)(m k g:ℝ)(hm:0≤m)(hk:0<k)
 (HL:Tendsto (fun i=>1/L i) l (𝓝 0))
 (HD:Tendsto (fun i=>d i/L i) l (𝓝 m))
 (HN:Tendsto (fun i=>(n i:ℝ)/L i) l (𝓝 ((total m m k-m-m)/2)))
 (HP:∀ᶠ i in l,0<L i∧2≤d i):
 Tendsto (fun i=>value (L i) (d i) g (n i)) l (𝓝 (-2*phase m k g/π)):=by
 let t:ℝ:=(total m m k-m-m)/2
 obtain ⟨T,cut⟩:=actual_cut_match m m k hm hm hk
 change 0<t at T
 change scaledRead 0 m m t=phaseSpace m m k/(2*π) at cut
 have E:0<m+m+2*t:=by linarith
 have PP:∀ᶠ i in l,0<L i∧2≤d i∧2≤d i:=HP.mono (fun i h=>⟨h.1,h.2,h.2⟩)
 have A:=actual_local_density_limit L d d n m m t hm hm T HL HD HD HN PP
 rw [←reader_zero m m t E.ne',cut] at A
 have D:Tendsto (fun i=>scaledDen (L i) (d i) (n i)) l (𝓝 (m+m+2*t)):=by
  simpa [scaledDen] using ((HD.add HD).add (HN.const_mul 2)).sub (HL.const_mul 2)
 have R:Tendsto (fun i=>ratio (L i) (d i) (n i)) l (𝓝 1):=by
  simpa [ratio] using (HL.div D E.ne').const_add 1
 have J: -2*phase m k g/π=g*(phaseSpace m m k/(2*π))*1:=by unfold phase;ring
 rw [J]
 apply ((A.const_mul g).mul R).congr'
 filter_upwards [HP] with i P
 exact (actual_energy_density_relation (L i) (d i) g (n i) P.1 P.2).symm

theorem born_phase_value(m k g:ℝ)(hk:0<k): -2*phase m k g/π=g*k^2/(32*π^2*total m m k):=by
 rw [phase,actual_phase m m k hk]
 field_simp [Real.pi_ne_zero,(add_pos (energy_pos m k hk) (energy_pos m k hk)).ne'] <;>ring

#print axioms actual_flat_vertex
#print axioms actual_s_wave
#print axioms phase_jet
#print axioms actual_flat_limit
#print axioms born_phase_value
end AdS5CFT4.Protected.GlobalContactFlatPhase
