import AdS5CFT4.Protected.KKScalarBubbleSum
import AdS5CFT4.Protected.BulkBubbleFlatPhaseSpace
import AdS5CFT4.Protected.S5HeatTraceGeometry
import AdS5CFT4.Perturbative.IIBCutShellMeasure

noncomputable section
namespace AdS5CFT4.Protected.KKScalarBubble
open Real MeasureTheory Set Filter Finset
open AdS5CFT4.Protected.BulkBubbleAdS5
open AdS5CFT4.Protected.S5Heat (surfaceVolume measured_surface_volume)
open scoped Topology

section Angle
variable {X ι:Type*}[MeasurableSpace X][Fintype ι][DecidableEq ι]
/-- Actual angular coupling to normalized constant harmonic. Real
orthonormal harmonics in the true round measure are the mathematical
input (previous measured zonal kernel and harmonic rank). -/
def overlap(μ:Measure X)(V:ℝ)(Y:ι→X→ℝ)(i j:ι):ℝ:=∫x,(1/Real.sqrt V)*Y i x*Y j x ∂μ

theorem constant_norm(μ:Measure X)[IsFiniteMeasure μ](V:ℝ)(H:0<V)(A:μ.real univ=V):
 (∫_x:X,(1/Real.sqrt V)^2 ∂μ)=1:=by
 rw [integral_const,smul_eq_mul,A,div_pow,Real.sq_sqrt H.le]
 field_simp [H.ne']

theorem actual_angular_coupling(μ:Measure X)(V:ℝ)(H:0<V)(Y:ι→X→ℝ)
 (Gram:∀i j, (∫x,Y i x*Y j x ∂μ)=if i=j then 1 else 0)(i j:ι):
 overlap μ V Y i j^2=if i=j then 1/V else 0:=by
 unfold overlap
 simp_rw [mul_assoc]
 rw [integral_const_mul,Gram i j]
 by_cases E:i=j <;>simp [E,div_pow,Real.sq_sqrt H.le]

theorem actual_finite_angular_sew(μ:Measure X)(V:ℝ)(H:0<V)(Y:ι→X→ℝ)
 (Gram:∀i j, (∫x,Y i x*Y j x ∂μ)=if i=j then 1 else 0)(g:ι→ℝ):
 (∑ i:ι,∑ j:ι,g i*g j*overlap μ V Y i j^2)=(1/V)*∑ i:ι,g i^2:=by
 rw [mul_sum]
 apply sum_congr rfl;intro i _
 rw [sum_eq_single i]
 · rw [actual_angular_coupling μ V H Y Gram];simp;ring
 · intro j _ hj;rw [actual_angular_coupling μ V H Y Gram];simp [Ne.symm hj]
 · simp
end Angle

def vol5(L:ℝ):ℝ:=surfaceVolume*L^5
lemma physical_vol5(L:ℝ):vol5 L=π^3*L^5:=by rw [vol5,measured_surface_volume]
def Gphys(L d r:ℝ):ℝ:=green d r/L^3
def physWeight(L:ℝ)(h:ℕ):ℝ:=B h/(vol5 L*L^3)

theorem actual_physical_sum {L r:ℝ}(H:0<L)(R:0<r)(R1:r<1):
 (∑' k:ℕ,S5Heat.multiplicity k*(Gphys L ((k:ℝ)+4) r)^2/vol5 L)=∑' h:ℕ,physWeight L h*Gphys L (dim h) r:=by
 have C:vol5 L≠0:=by rw [physical_vol5];positivity
 have A(k:ℕ):S5Heat.multiplicity k*(Gphys L ((k:ℝ)+4) r)^2/vol5 L=(1/(vol5 L*L^6))*(S5Heat.multiplicity k*green ((k:ℝ)+4) r^2):=by
  unfold Gphys;field_simp [H.ne',C] <;>ring
 have D(h:ℕ):physWeight L h*Gphys L (dim h) r=(1/(vol5 L*L^6))*level r h:=by
  unfold physWeight Gphys level;field_simp [H.ne',C] <;>ring
 simp_rw [A,D,tsum_mul_left]
 rw [(actual_full_sum r R R1).2]

def density10(L:ℝ)(h:ℕ):ℝ:=physWeight L h/spacing L 4 4 h
def reader10(e t:ℝ):ℝ:=(t+e)*(t+2*e)*(t+3*e)^3*(t+4*e)*(t+5*e)/(6720*π^5*(2*t+7*e))

theorem actual_scaled_density10(L:ℝ)(H:0<L)(h:ℕ):density10 L h=reader10 (1/L) ((h:ℝ)/L):=by
 unfold density10 physWeight
 rw [physical_vol5,actual_mass_spacing L 4 4 H h]
 unfold B reader10
 have A:0≤(h:ℝ):=Nat.cast_nonneg h
 have E:2*(h:ℝ)+7≠0:=by linarith
 have F:2*((h:ℝ)/L)+7*(1/L)=(2*(h:ℝ)+7)/L:=by ring
 rw [F]
 field_simp [H.ne',Real.pi_ne_zero,E] <;>ring_nf
 have HZ : 7+(h:ℝ)*2≠0:=by positivity
 field_simp [HZ] <;>ring

def flatRho10(Q:ℝ):ℝ:=(AdS5CFT4.Perturbative.IIBCut.phaseMeasure Q).real univ/(2*π)^9

theorem actual_flatRho10{Q:ℝ}(H:0<Q):flatRho10 Q=Q^6/(860160*π^5):=by
 unfold flatRho10
 rw [AdS5CFT4.Perturbative.IIBCut.phase_mass H]
 field_simp [Real.pi_ne_zero] <;>ring

theorem density_reader_zero(t:ℝ)(H:0<t):reader10 0 t=flatRho10 (2*t):=by
 rw [actual_flatRho10 (by positivity)]
 unfold reader10
 simp only [mul_zero,add_zero]
 field_simp [H.ne',Real.pi_ne_zero] <;>ring

theorem actual_flat_tower_limit {ι:Type*}{l:Filter ι}(L:ι→ℝ)(h:ι→ℕ)(t:ℝ)(T:0<t)
 (HL:Tendsto (fun i=>1/L i) l (𝓝 0))
 (HH:Tendsto (fun i=>(h i:ℝ)/L i) l (𝓝 t))
 (HP:∀ᶠ i in l,0<L i):
 Tendsto (fun i=>density10 (L i) (h i)) l (𝓝 (flatRho10 (2*t))):=by
 let F:ℝ×ℝ→ℝ:=fun p=>reader10 p.1 p.2
 have C:ContinuousAt F (0,t):=by unfold F reader10;fun_prop (disch:=simp <;> positivity)
 have J:=C.tendsto.comp (HL.prodMk_nhds HH)
 change Tendsto (fun i=>reader10 (1/L i) ((h i:ℝ)/L i)) l (𝓝 (reader10 0 t)) at J
 rw [density_reader_zero t T] at J
 apply J.congr'
 filter_upwards [HP] with i H
 exact (actual_scaled_density10 (L i) H (h i)).symm

#print axioms actual_angular_coupling
#print axioms actual_finite_angular_sew
#print axioms actual_physical_sum
#print axioms actual_flatRho10
#print axioms actual_flat_tower_limit
end AdS5CFT4.Protected.KKScalarBubble
