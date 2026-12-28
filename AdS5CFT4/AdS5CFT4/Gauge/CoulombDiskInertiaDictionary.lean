import AdS5CFT4.Gauge.CoulombDiskInertiaColor
import AdS5CFT4.Gauge.CoulombDiskBrokenStatic
import AdS5CFT4.Protected.KKVectorSourceUnit
/-! Absolute same-source normalization across the planar disk scalar
distribution and selected actual transverse static radial response.
The matrix-action coupling g satisfies g²=2πg_s as independently
derived from D3 DBI kinetic T3(2πα′)^2=1/g² (Moduli.CoulombRProbe);
the common convention gYM²=4πg_s is twice g². True D3 five-form
quantization independently fixes L⁴ and the unit SO(2) source
coupling. No arbitrary fitted equality of static response and
inertia. Boundary current interpretation uses the classical
variational dictionary for outward canonical radial momentum. -/
noncomputable section
namespace AdS5CFT4.Gauge.CoulombDiskInertia
open Real Matrix Set Filter
open AdS5CFT4.Moduli (Positions)
open AdS5CFT4.Moduli.CoulombR
open AdS5CFT4.Moduli.RGWall.Disk.CB (k kpos)
open AdS5CFT4.Gauge.SO6 (plane)
open AdS5CFT4.Gauge.CoulombDiskCurrent (W Q2 Q4 UV_flux)
open AdS5CFT4.Gauge.CoulombDiskBroken (staticMode actual_static_UV_flux)
open AdS5CFT4.Protected.KK.RVector (inverseCoupling physical_source)
open scoped Topology
def mixedMagnitude(L a G:ℝ):ℝ:=inverseCoupling L G/L*(k L a*a/L)
theorem actual_absolute_coefficient {gs α L G10 G r a g:ℝ}(hg:0<gs)(ha:0<α)(hl:0<L)(ht:0<G10)
    (hG:0<G)(hr:0<r)(N:ℕ)
    (flux:Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:Moduli.EHZeroModeMatches L G10 G)
    (c:g^2=2*π*gs):
    mixedMagnitude L a G=(N:ℝ)*a^2/(4*g^2*positionScale α^2):=by
  have R: L^4=4*π*gs*(N:ℝ)*α^2:=(Moduli.quantized_flux_iff_charge hg hr 1 (L^4) N).mp flux
  have N0:(N:ℝ)≠0:=by
    intro e
    rw [e] at R
    have P:0<L^4:=by positivity
    nlinarith
  rw [mixedMagnitude,(physical_source hg ha hl ht hG hr N flux iib red).1]
  calc
    _=(N:ℝ)^2*a^2/(8*π^2*L^4):=by unfold k;field_simp [hl.ne',Real.pi_ne_zero] <;>ring
    _=_:=by rw [R,c,positionScale];field_simp [hg.ne',ha.ne',Real.pi_ne_zero,N0] <;>ring
theorem actual_mixed_response {L a:ℝ}(hl:0<L)(ha:0<a)(G:ℝ):
    Tendsto (fun z=> -(inverseCoupling L G/L)*(W L a (-1) z*deriv (staticMode L a) z))
      (𝓝[>] (0:ℝ)) (𝓝 (mixedMagnitude L a G)):=by
  have J:=(actual_static_UV_flux hl ha).const_mul (-(inverseCoupling L G/L))
  convert J using 1
  unfold mixedMagnitude
  ring
theorem actual_two_response {L a:ℝ}(hl:0<L)(ha:0<a)(G:ℝ):
    Tendsto (fun z=> -(inverseCoupling L G/L)*(W L a (-4) z*deriv (Q2 L a) z))
      (𝓝[>] (0:ℝ)) (𝓝 (2*mixedMagnitude L a G)):=by
  have J:=((UV_flux hl ha).2).const_mul (-(inverseCoupling L G/L))
  convert J using 1
  unfold mixedMagnitude
  ring
theorem actual_four_response {L a:ℝ}(hl:0<L)(ha:0<a)(G:ℝ):
    Tendsto (fun z=> -(inverseCoupling L G/L)*(W L a 2 z*deriv Q4 z))
      (𝓝[>] (0:ℝ)) (𝓝 0):=by
  simpa using ((UV_flux hl ha).1).const_mul (-(inverseCoupling L G/L))
theorem actual_disk_inertia_readout {gs α L G10 G r a g:ℝ}(hg:0<gs)(ha:0<α)(hl:0<L)(ht:0<G10)
    (hG:0<G)(hr:0<r)(hap:0<a)(N:ℕ)(Y:Positions N)
    (moment:∀i,colorMoment Y i=(N:ℝ)*diskMoment a i)
    (flux:Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:Moduli.EHZeroModeMatches L G10 G)
    (c:g^2=2*π*gs):
    Tendsto (fun z=> -(inverseCoupling L G/L)*(W L a (-4) z*deriv (Q2 L a) z))
      (𝓝[>] (0:ℝ)) (𝓝 (inertia g (eigenvalues α Y) (plane 0 1 1) (plane 0 1 1)))∧
    (∀ (i j:Fin 6) (_:i.val<2) (_:2 ≤ j.val),
    Tendsto (fun z=> -(inverseCoupling L G/L)*(W L a (-1) z*deriv (staticMode L a) z))
      (𝓝[>] (0:ℝ)) (𝓝 (inertia g (eigenvalues α Y) (plane i j 1) (plane i j 1))))∧
    (∀ (i j:Fin 6) (_:i≠j) (_:2 ≤ i.val) (_:2 ≤ j.val),
    
    Tendsto (fun z=> -(inverseCoupling L G/L)*(W L a 2 z*deriv Q4 z))
      (𝓝[>] (0:ℝ)) (𝓝 (inertia g (eigenvalues α Y) (plane i j 1) (plane i j 1)))):=by
  obtain ⟨C,M,F⟩:=actual_three_classes g α a Y moment
  have E:=actual_absolute_coefficient (a:=a) hg ha hl ht hG hr N flux iib red c
  refine ⟨?_,?_,?_⟩
  · have J:=actual_two_response hl hap G
    rw [E] at J
    rw [C]
    convert J using 2 <;>ring
  · intro i j hi hj
    rw [M i j hi hj,←E]
    exact actual_mixed_response hl hap G
  · intro i j ij hi hj
    rw [F i j ij hi hj]
    exact actual_four_response hl hap G
#print axioms actual_absolute_coefficient
#print axioms actual_disk_inertia_readout
end AdS5CFT4.Gauge.CoulombDiskInertia
