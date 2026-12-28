import AdS5CFT4.Gauge.CartanVorticalResponse
import AdS5CFT4.Gauge.CartanVorticalFermiMoment
import AdS5CFT4.Gauge.CartanChiralLandau
/-! Weak R-vortical normalization through the independently checked
three physical spinor Cartan weights. External field-theory input:
the covariant massless chiral Weyl vortical kinetic integral is
q ω/(2π²)∫₀∞ p[nF(p−ν)+nF(p+ν)]dp, in the vorticity convention
ω=(∂x u_y−∂y u_x)/2. The integral and all spinor/color traces are
See Landsteiner–Megías–Peña-Benitez arXiv:1103.5006v2 eqs.(3),(20),(22),(25); their conductivity multiplies the full curl, here ω is half the curl.
proved here. The temperature-only piece vanishes by Tr q=0;
neither an interacting QFT nonrenormalization theorem nor the
full finite-density gravito-magnetic response is asserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanVortical
open Real Filter Set
open scoped Topology
open AdS5CFT4.Gauge.CartanChiral
def chemical (a b c:ℝ)(i:Fin 4):ℝ:=w₁ i*a+w₂ i*b+w₃ i*c
theorem mixed_grav_trace:(∑i:Fin 4,w₁ i)=0 ∧ (∑i:Fin 4,w₂ i)=0 ∧ (∑i:Fin 4,w₃ i)=0:=by
  norm_num [w₁,w₂,w₃,Fin.sum_univ_four]
theorem chemical_square_trace(a b c:ℝ):
    (∑i:Fin 4,w₁ i*(chemical a b c i)^2)=b*c:=by
  norm_num [w₁,w₂,w₃,chemical,Fin.sum_univ_four]
  ring
def oneWeylCVE (q ω T ν:ℝ):ℝ:=q*ω/(2*Real.pi^2)*pairEnergyMoment T ν
def spinorCVE (ω T a b c:ℝ):ℝ:=∑i:Fin 4,oneWeylCVE (w₁ i) ω T (chemical a b c i)
theorem true_free_spinor {T:ℝ}(tp:0<T)(ω a b c:ℝ):
    spinorCVE ω T a b c=ω*b*c/(4*Real.pi^2):=by
  unfold spinorCVE oneWeylCVE
  simp_rw [actual_energy_moment tp]
  norm_num [Fin.sum_univ_four,w₁,w₂,w₃,chemical]
  ring
def finiteColorCVE (N:ℕ)(ω T a b c:ℝ):ℝ:=
  ∑i:Fin (AdS5CFT4.Gauge.Anomaly.adjointDim N)×Fin 4,oneWeylCVE (w₁ i.2) ω T (chemical a b c i.2)
theorem actual_finite_color {T:ℝ}(tp:0<T)(N:ℕ)(hn:0<N)(ω a b c:ℝ):
    finiteColorCVE N ω T a b c=((N:ℝ)^2-1)/(4*Real.pi^2)*ω*b*c:=by
  unfold finiteColorCVE
  rw [Fintype.sum_prod_type]
  have E:(∑i:Fin 4,oneWeylCVE (w₁ i) ω T (chemical a b c i))=ω*b*c/(4*Real.pi^2):=true_free_spinor tp ω a b c
  simp_rw [E]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have K:((AdS5CFT4.Gauge.Anomaly.adjointDim N:ℕ):ℝ)+1=(N:ℝ)^2:=by
    exact_mod_cast AdS5CFT4.Gauge.Anomaly.actual_adjoint_rank N hn
  have W:((AdS5CFT4.Gauge.Anomaly.adjointDim N:ℕ):ℝ)=(N:ℝ)^2-1:=by linarith
  rw [W]
  ring
theorem classical_minus_free {gs α L G10 G r H ω T a b c:ℝ}
    (hg:0<gs)(ha:0<α)(lp:0<L)(ht:0<G10)(gp:0<G)(hr:0<r)(tp:0<T)(N:ℕ)(hn:0<N)
    (flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*Real.pi)^4*α^2*N)
    (iib:16*Real.pi*G10=(2*Real.pi)^7*gs^2*α^4)
    (red:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G):
    Tendsto (fun R=>covariantCurrent L H G ω b c R-finiteColorCVE N ω T a b c) atTop
      (𝓝 (ω*b*c/(4*Real.pi^2))) :=by
  rw [actual_finite_color tp N hn]
  have S:=(D3_vortical (H:=H) (ω:=ω) (m:=b) (n:=c) hg ha lp ht gp hr N flux iib red).sub_const
    (((N:ℝ)^2-1)/(4*Real.pi^2)*ω*b*c)
  have E:(N:ℝ)^2/(4*Real.pi^2)*ω*b*c-((N:ℝ)^2-1)/(4*Real.pi^2)*ω*b*c=ω*b*c/(4*Real.pi^2):=by ring
  rw [E] at S
  exact S
#print axioms mixed_grav_trace
#print axioms chemical_square_trace
#print axioms actual_finite_color
#print axioms classical_minus_free
end AdS5CFT4.Gauge.CartanVortical
