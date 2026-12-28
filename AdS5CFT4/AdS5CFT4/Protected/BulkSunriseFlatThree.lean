import AdS5CFT4.Protected.BulkSunriseAdS5Spectrum
import AdS5CFT4.Protected.BulkBubbleFlatPhaseSpace
noncomputable section
namespace AdS5CFT4.Protected.BulkSunrise
open Real Filter Set MeasureTheory
open AdS5CFT4.Protected.BulkBubbleAdS5 (energy total phaseSpace actual_phase spacing actual_mass_spacing)
open scoped Interval Topology
theorem invariant_jet(M:ℝ):HasDerivAt (fun x:ℝ=>x^2) (2*M) M:=by simpa using hasDerivAt_pow 2 M
def outerK(Q M:ℝ):ℝ:=(Q^2-M^2)/(2*Q)
lemma kpos(Q M:ℝ)(HQ:0<Q)(HM:0<M)(H:M<Q):0<outerK Q M:=by unfold outerK;apply div_pos _ (by positivity);nlinarith [mul_pos (sub_pos.mpr H) (add_pos HQ HM)]
lemma massless_energy(k:ℝ)(K:0≤k):energy 0 k=k:=by unfold energy;simp [Real.sqrt_sq K]
lemma actual_outer_total(Q M:ℝ)(HQ:0<Q)(HM:0<M)(H:M<Q):total M 0 (outerK Q M)=Q:=by
 have K:=kpos Q M HQ HM H
 have E:M^2+(outerK Q M)^2=((Q^2+M^2)/(2*Q))^2:=by unfold outerK;field_simp [HQ.ne']<;>ring
 unfold total
 rw [massless_energy _ K.le,energy,E,Real.sqrt_sq (by positivity)]
 unfold outerK;field_simp [HQ.ne']<;>ring
lemma actual_inner_total(M:ℝ)(HM:0<M):total 0 0 (M/2)=M:=by unfold total;simp_rw [massless_energy _ (show 0≤M/2 by positivity)];ring
lemma outer_phase(Q M:ℝ)(HQ:0<Q)(HM:0<M)(H:M<Q):phaseSpace M 0 (outerK Q M)=(Q^2-M^2)^2/(64*π*Q^3):=by
 rw [actual_phase M 0 (outerK Q M) (kpos Q M HQ HM H),actual_outer_total Q M HQ HM H]
 unfold outerK;field_simp [HQ.ne',pi_ne_zero]<;>ring
lemma inner_phase(M:ℝ)(HM:0<M):phaseSpace 0 0 (M/2)=M/(64*π):=by
 rw [actual_phase 0 0 (M/2) (by positivity),actual_inner_total M HM]
 field_simp [HM.ne',pi_ne_zero]<;>ring
def phaseDensity(Q M:ℝ):ℝ:=(2*M/(2*π))*phaseSpace M 0 (outerK Q M)*phaseSpace 0 0 (M/2)
def phaseThree(Q:ℝ):ℝ:=∫M in (0:ℝ)..Q,phaseDensity Q M
lemma actual_density(Q M:ℝ)(HQ:0<Q)(HM:0<M)(H:M<Q):phaseDensity Q M=M^2*(Q^2-M^2)^2/(4096*π^3*Q^3):=by
 unfold phaseDensity;rw [outer_phase Q M HQ HM H,inner_phase M HM];field_simp [HQ.ne',pi_ne_zero]<;>ring
lemma phase_L1(Q:ℝ)(HQ:0<Q):IntervalIntegrable (phaseDensity Q) volume 0 Q:=by
 have T:IntervalIntegrable (fun M:ℝ=>M^2*(Q^2-M^2)^2/(4096*π^3*Q^3)) volume 0 Q:=Continuous.intervalIntegrable (by fun_prop) ..
 apply T.congr_uIoo;intro M H
 rw [uIoo_of_le HQ.le] at H
 exact (actual_density Q M HQ H.1 H.2).symm
lemma primitive(Q:ℝ)(HQ:0<Q):(∫M in (0:ℝ)..Q,M^2*(Q^2-M^2)^2)=8*Q^7/105:=by
 let F:=fun m:ℝ=>Q^4*m^3/3-2*Q^2*m^5/5+m^7/7
 have E(m:ℝ):HasDerivAt F (m^2*(Q^2-m^2)^2) m:=by
   have J:=(((hasDerivAt_pow 3 m).const_mul (Q^4/3)).sub ((hasDerivAt_pow 5 m).const_mul (2*Q^2/5))).add ((hasDerivAt_pow 7 m).const_mul (1/7:ℝ))
   convert J using 1 <;>(try funext x)<;>simp [F]<;>ring
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun m _=>E m) (Continuous.intervalIntegrable (by fun_prop) ..)]
 unfold F;ring
theorem actual_phase_three(Q:ℝ)(HQ:0<Q):phaseThree Q=Q^4/(53760*π^3):=by
 unfold phaseThree
 have E:(∫M in (0:ℝ)..Q,phaseDensity Q M)=(1/(4096*π^3*Q^3))*(∫M in (0:ℝ)..Q,M^2*(Q^2-M^2)^2):=by
   rw [←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr_Ioo_of_le HQ.le;intro M H
   rw [actual_density Q M HQ H.1 H.2];ring
 rw [E,primitive Q HQ];field_simp [HQ.ne',pi_ne_zero]<;>ring
def rhoThree(Q:ℝ):ℝ:=phaseThree Q/(2*π)
def density(L:ℝ)(n:ℕ):ℝ:=(beta n/L^6)/spacing L 4 8 n
def reader(e t:ℝ):ℝ:=(t+e)*(t+2*e)*(t+3*e)*(t+5*e)*(t+7*e)*(4*t^2+68*t*e+243*e^2)/(3360*π^4*(2*t+9*e)*(2*t+11*e)^2)
theorem actual_scaled(L:ℝ)(HL:0<L)(n:ℕ):density L n=reader (1/L) ((n:ℝ)/L):=by
 unfold density beta b
 rw [actual_mass_spacing L 4 8 HL]
 unfold reader
 have A:0≤(n:ℝ):=Nat.cast_nonneg n
 rw [show 4+8+2*(n:ℝ)-1=2*n+11 by ring,
   show 2*((n:ℝ)/L)+9*(1/L)=(2*n+9)/L by ring,
   show 2*((n:ℝ)/L)+11*(1/L)=(2*n+11)/L by ring]
 field_simp [HL.ne',pi_ne_zero,show 2*(n:ℝ)+9≠0 by positivity,show 2*(n:ℝ)+11≠0 by positivity]<;>ring
lemma reader_zero(t:ℝ)(T:0<t):reader 0 t=rhoThree (2*t):=by
 unfold rhoThree;rw [actual_phase_three (2*t) (by positivity)]
 unfold reader;simp only [mul_zero,add_zero]
 field_simp [T.ne',pi_ne_zero]<;>ring
theorem actual_flat_three {ι:Type*}{l:Filter ι}(L:ι→ℝ)(n:ι→ℕ)(t:ℝ)(T:0<t)
 (HL:Tendsto (fun i=>1/L i) l (𝓝 0))(HN:Tendsto (fun i=>(n i:ℝ)/L i) l (𝓝 t))(HP:∀ᶠ i in l,0<L i):
 Tendsto (fun i=>density (L i) (n i)) l (𝓝 (rhoThree (2*t))) :=by
 let F:ℝ×ℝ→ℝ:=fun p=>reader p.1 p.2
 have C:ContinuousAt F (0,t):=by unfold F reader;fun_prop (disch:=simp <;>positivity)
 have J:=C.tendsto.comp (HL.prodMk_nhds HN)
 change Tendsto (fun i=>reader (1/L i) ((n i:ℝ)/L i)) l (𝓝 (reader 0 t)) at J
 rw [reader_zero t T] at J
 apply J.congr'
 filter_upwards [HP] with i H
 exact (actual_scaled (L i) H (n i)).symm
#print axioms actual_outer_total
#print axioms actual_phase_three
#print axioms phase_L1
#print axioms actual_flat_three
end AdS5CFT4.Protected.BulkSunrise
