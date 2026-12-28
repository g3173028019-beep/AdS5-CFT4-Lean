import AdS5CFT4.Localization.DyonicSchwingerPositive
/-! Per-mode genuine triple Laplace/Gamma integral on positive
Schwinger coordinates. This is the convergent mathematical building
block entering 2409.12786 Eq.4.4; not an analytic continuation or
proof of the proposed full finite-rank mass correlator. -/
noncomputable section
open Real MeasureTheory UpperHalfPlane Matrix Set
open scoped MatrixGroups UpperHalfPlane
namespace AdS5CFT4.Localization.DyonicSchwinger
open IIBR4Lattice DGWLattice
abbrev posMeasure:Measure ℝ:=volume.restrict (Ioi 0)
abbrev Triple:=ℝ×ℝ×ℝ
abbrev tripleMeasure:Measure Triple:=posMeasure.prod (posMeasure.prod posMeasure)

def a1(ρ:SL(2,ℤ))(z:ℍ):ℝ:=1/cost z (charge ρ)
def a2(z:ℍ)(v:Lattice):ℝ:=cost z v
def a3(ρ:SL(2,ℤ))(z:ℍ)(v:Lattice):ℝ:=π^2*(pairing (charge ρ) v:ℝ)^2/cost z (charge ρ)
def gammaWeight(u a t:ℝ):ℝ:=t^(u-1)*exp (-a*t)/Gamma u
def tripleWeight(u t:Triple):ℝ:=
  t.1^(u.1-1)/Gamma u.1*(t.2.1^(u.2.1-1)/Gamma u.2.1)*(t.2.2^(u.2.2-1)/Gamma u.2.2)
def gammaMode(ρ:SL(2,ℤ))(z:ℍ)(u t:Triple)(v:Lattice):ℝ:=
  tripleWeight u t*heat ρ z t.1 t.2.1 t.2.2 v

def powerMode(ρ:SL(2,ℤ))(z:ℍ)(u:Triple)(v:Lattice):ℝ:=
  if pairing (charge ρ) v=0 then 0 else
    (a1 ρ z)^(-u.1)*(a2 z v)^(-u.2.1)*(a3 ρ z v)^(-u.2.2)

theorem gamma_read{u a:ℝ}(U:0<u)(A:0<a):
    (∫t,gammaWeight u a t ∂posMeasure)=a^(-u):=by
  unfold gammaWeight posMeasure
  simp_rw [neg_mul]
  rw [integral_div,integral_rpow_mul_exp_neg_mul_Ioi U A,one_div,Real.inv_rpow A.le]
  have G:=Gamma_pos_of_pos U
  rw [rpow_neg A.le]
  field_simp [G.ne',(rpow_pos_of_pos A u).ne'] <;>ring

theorem gamma_int{u a:ℝ}(U:0<u)(A:0<a):
    Integrable (gammaWeight u a) posMeasure:=by
  apply Integrable.of_integral_ne_zero
  rw [gamma_read U A]
  exact (rpow_pos_of_pos A _).ne'

theorem scales_positive(ρ:SL(2,ℤ))(z:ℍ)(v:Lattice)(H:pairing (charge ρ) v≠0):
    0<a1 ρ z ∧ 0<a2 z v ∧ 0<a3 ρ z v:=by
  have V:v≠0:=by intro E;apply H;subst v;simp [pairing]
  have A:=cost_strict z (charge ρ) (charge_nonzero ρ)
  have B:=cost_strict z v V
  have P:(pairing (charge ρ) v:ℝ)≠0:=by exact_mod_cast H
  unfold a1 a2 a3
  exact ⟨by positivity,B,by positivity⟩

theorem gamma_factor(ρ:SL(2,ℤ))(z:ℍ)(u t:Triple)(v:Lattice)
    (H:pairing (charge ρ) v≠0):
    gammaMode ρ z u t v=
      gammaWeight u.1 (a1 ρ z) t.1*
        (gammaWeight u.2.1 (a2 z v) t.2.1*gammaWeight u.2.2 (a3 ρ z v) t.2.2):=by
  have E:-(t.1/cost z (charge ρ))-t.2.1*cost z v-t.2.2*π^2*(pairing (charge ρ) v:ℝ)^2/cost z (charge ρ)=
      -(a1 ρ z)*t.1+(-(a2 z v)*t.2.1)+(-(a3 ρ z v)*t.2.2):=by
    unfold a1 a2 a3;ring
  unfold gammaMode tripleWeight heat gammaWeight
  rw [if_neg H,E,exp_add,exp_add]
  ring

theorem mode_integrable(ρ:SL(2,ℤ))(z:ℍ)(u:Triple)(U:0<u.1)(V:0<u.2.1)(W:0<u.2.2)(v:Lattice):
    Integrable (fun t↦gammaMode ρ z u t v) tripleMeasure:=by
  by_cases H:pairing (charge ρ) v=0
  · simp [gammaMode,heat,H]
  · have A:=scales_positive ρ z v H
    simp_rw [gamma_factor ρ z u _ v H]
    exact (gamma_int U A.1).mul_prod ((gamma_int V A.2.1).mul_prod (gamma_int W A.2.2))

theorem triple_actual(ρ:SL(2,ℤ))(z:ℍ)(u:Triple)(U:0<u.1)(V:0<u.2.1)(W:0<u.2.2)(v:Lattice):
    (∫t,gammaMode ρ z u t v ∂tripleMeasure)=powerMode ρ z u v:=by
  unfold powerMode
  by_cases H:pairing (charge ρ) v=0
  · simp [gammaMode,heat,H]
  · have A:=scales_positive ρ z v H
    simp_rw [gamma_factor ρ z u _ v H]
    rw [integral_prod_mul (gammaWeight u.1 (a1 ρ z)) (fun w:ℝ×ℝ↦gammaWeight u.2.1 (a2 z v) w.1*gammaWeight u.2.2 (a3 ρ z v) w.2),
      integral_prod_mul (gammaWeight u.2.1 (a2 z v)) (gammaWeight u.2.2 (a3 ρ z v)),
      gamma_read U A.1,gamma_read V A.2.1,gamma_read W A.2.2,if_neg H]
    ring
#print axioms mode_integrable
#print axioms triple_actual
end AdS5CFT4.Localization.DyonicSchwinger
