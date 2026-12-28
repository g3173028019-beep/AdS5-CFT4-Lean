import AdS5CFT4.Protected.GlobalQuarticFock
import AdS5CFT4.Protected.GlobalKKExtremalOverlap
import AdS5CFT4.Moduli.GlobalKGCenter
import AdS5CFT4.Protected.GlobalCylinderSpectral
/-! First ordinary ground two-particle Fock energy shift from the
actual normal-ordered local g φ⁴/4! Hamiltonian in global AdS5.
The scalar has standard log-free Δ≥2; g has length units in five
dimensions for unit real scalar kinetic normalization. This is a
selected canonical scalar interaction, not the complete IIB quartic
action, gravity exchange, or quantum loop calculation. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalQuartic
open Real MeasureTheory Polynomial AdS5CFT4.Moduli.GlobalKG
open AdS5CFT4.Moduli.Global (area3 unit3_area)
open scoped Polynomial Interval

def normFactor(L Δ:ℝ):ℝ:=(area3.real Set.univ*measuredKGnorm L Δ 0 0)⁻¹

theorem actual_norm_factor {L Δ:ℝ}(hL:0<L)(hΔ:2≤Δ):
 normFactor L Δ=(Δ-1)/(2*π^2*L^3):=by
 unfold normFactor
 rw [unit3_area,zeroAngular_norm hL hΔ]
 norm_num
 have J:0<Δ-1:=by linarith
 field_simp [hL.ne',Real.pi_ne_zero,J.ne'] <;>ring

def normalizedMode(L Δ x:ℝ):ℝ:=sqrt (normFactor L Δ)*mode Δ 0 0 x

theorem actual_unit_norm {L Δ:ℝ}(hL:0<L)(hΔ:2≤Δ):
 (sqrt (normFactor L Δ))^2*area3.real Set.univ*measuredKGnorm L Δ 0 0=1:=by
 have E:0<normFactor L Δ:=by
   rw [actual_norm_factor hL hΔ]
   have H:0<Δ-1:=by linarith
   positivity
 rw [sq_sqrt E.le]
 unfold normFactor
 have Q:0<area3.real Set.univ*measuredKGnorm L Δ 0 0:=by
   rw [unit3_area];exact mul_pos (by positivity) (positive_measured_KGnorm hL hΔ 0 0).2
 rw [mul_assoc,inv_mul_cancel₀ Q.ne']

lemma literal_ground_power {Δ x:ℝ}(hΔ:2≤Δ):mode Δ 0 0 x=(1-x)^(Δ/2):=by
 unfold mode AdS4CFT3.GlobalSpectrum.prefactor
 simp [AdS5CFT4.Protected.GlobalKKResonance.poly_ground hΔ]

/-- Original invariant quartic Hamiltonian volume with all four
copies of the actual unit-KG ground wave. Includes the true angular
area and not an assumed radial norm. -/
def quarticVolume(L Δ:ℝ):ℝ:=area3.real Set.univ*
 (∫x in (0:ℝ)..1,AdS5CFT4.Moduli.GlobalKG.volume L x*normalizedMode L Δ x^4)

theorem true_quartic_integrand {L Δ x:ℝ}(hL:0<L)(hΔ:2≤Δ)(hx:0<x)(h1:x<1):
 AdS5CFT4.Moduli.GlobalKG.volume L x*normalizedMode L Δ x^4=
 (L^5/2)*(normFactor L Δ)^2*x*(1-x)^(2*Δ-3):=by
 have E:0<normFactor L Δ:=by
   rw [actual_norm_factor hL hΔ]
   have H:0<Δ-1:=by linarith
   positivity
 have Q:0<1-x:=sub_pos.mpr h1
 unfold AdS5CFT4.Moduli.GlobalKG.volume normalizedMode
 rw [literal_ground_power hΔ,mul_pow,show sqrt (normFactor L Δ)^4=(normFactor L Δ)^2 by
     rw [show (4:ℕ)=2*2 by norm_num,pow_mul,sq_sqrt E.le],
   ←rpow_natCast ((1-x)^(Δ/2)) 4,←rpow_mul Q.le,
   show (Δ/2)*((4:ℕ):ℝ)=2*Δ by push_cast;ring,
   show (1-x)^(2*Δ-3)=(1-x)^(2*Δ)/(1-x)^3 by
     rw [rpow_sub Q]
     exact congrArg (fun t:ℝ=>(1-x)^(2*Δ)/t) (Real.rpow_natCast (1-x) 3)]
 field_simp [Q.ne'] <;>ring

theorem ground_beta {Δ:ℝ}(hΔ:2≤Δ):
 (∫x in (0:ℝ)..1,x*(1-x)^(2*Δ-3))=1/((2*Δ-2)*(2*Δ-1)):=by
 have p:0<2*Δ-2:=by linarith
 have q:0<2*Δ-1:=by linarith
 have H:=AdS5CFT4.Protected.Witten.Contact.beta_integral (u:=2) (v:=2*Δ-2) (by norm_num) p
 simp only [show (2:ℝ)-1=1 by norm_num,Real.rpow_one,show (2*Δ-2)-1=2*Δ-3 by ring] at H
 rw [show (2:ℝ)+(2*Δ-2)=2*Δ by ring,show Gamma 2=1 by simpa using (Gamma_nat_eq_factorial 1),
   show Gamma (2*Δ)=(2*Δ-1)*Gamma (2*Δ-1) by
     convert Gamma_add_one q.ne' using 1 <;>congr 1 <;>ring,
   show Gamma (2*Δ-1)=(2*Δ-2)*Gamma (2*Δ-2) by
     convert Gamma_add_one p.ne' using 1 <;>congr 1 <;>ring] at H
 rw [H]
 have G:(Gamma (2*Δ-2))≠0:=(Gamma_pos_of_pos p).ne'
 apply (div_eq_div_iff (mul_ne_zero q.ne' (mul_ne_zero p.ne' G)) (mul_ne_zero p.ne' q.ne')).2
 ring

theorem measured_quartic {L Δ:ℝ}(hL:0<L)(hΔ:2≤Δ):
 quarticVolume L Δ=(Δ-1)/(8*π^2*L*(2*Δ-1)):=by
 have E:(∫x in (0:ℝ)..1,AdS5CFT4.Moduli.GlobalKG.volume L x*normalizedMode L Δ x^4)=
  ((L^5/2)*(normFactor L Δ)^2)*(∫x in (0:ℝ)..1,x*(1-x)^(2*Δ-3)):=by
   rw [←intervalIntegral.integral_const_mul]
   apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
   intro x hx
   exact (true_quartic_integrand hL hΔ hx.1 hx.2).trans (by ring)
 unfold quarticVolume
 rw [E,ground_beta hΔ,actual_norm_factor hL hΔ,unit3_area]
 field_simp [hL.ne',Real.pi_ne_zero,show 2*Δ-2≠0 by linarith,show 2*Δ-1≠0 by linarith]
 <;>ring

def energyRead(L Δ g:ℝ)(n:ℕ):ℝ:=g/((4:ℕ).factorial:ℝ)*expected n*quarticVolume L Δ

/-- Actual first-order energy matrix elements; ordinary isolated
nondegenerate perturbation theory identifies the diagonal 2-state
matrix element with the first-order energy shift. Normal ordering
removes vacuum/one-particle shifts in this specified sector. -/
theorem physical_energy_shift {L Δ:ℝ}(hL:0<L)(hΔ:2≤Δ)(g:ℝ):
 energyRead L Δ g 0=0∧energyRead L Δ g 1=0∧
 energyRead L Δ g 2=g*(Δ-1)/(16*π^2*L*(2*Δ-1)):=by
 unfold energyRead
 rw [ground_expectations.1,ground_expectations.2.1,ground_expectations.2.2,measured_quartic hL hΔ]
 norm_num [Nat.factorial]
 field_simp [hL.ne',Real.pi_ne_zero,show 2*Δ-1≠0 by linarith] <;>ring

#print axioms actual_unit_norm
#print axioms measured_quartic
#print axioms physical_energy_shift
end AdS5CFT4.Protected.GlobalQuartic
