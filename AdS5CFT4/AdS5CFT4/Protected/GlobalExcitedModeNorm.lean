import AdS5CFT4.Protected.GlobalQuarticEnergy
/-! All one-particle ingredients of the first excited global AdS5
two-particle scalar singlet. Both excited radial and angular-vector
amplitudes come from the independently measured original KG norm
with the actual normalized Jacobi polynomial P(0)=1. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalQuartic.Excited
open Real Polynomial AdS5CFT4.Moduli.GlobalKG
open scoped Polynomial

lemma radial_poly(Δ x:ℝ):(poly Δ 0 1).eval x=1-(Δ+1)*x/2:=by
 unfold poly AdS4CFT3.GlobalSpectrum.truncPoly
 simp [Finset.sum_range_succ,AdS4CFT3.GlobalSpectrum.coeff,AdS4CFT3.GlobalSpectrum.coeff_zero,
   AdS4CFT3.GlobalSpectrum.coeff_succ]
 ring

lemma angular_poly(Δ x:ℝ):(poly Δ 1 0).eval x=1:=by
 unfold poly AdS4CFT3.GlobalSpectrum.truncPoly
 simp [Finset.sum_range_succ,AdS4CFT3.GlobalSpectrum.coeff_zero]

theorem radial_one_mode(Δ x:ℝ):mode Δ 0 1 x=(1-x)^(Δ/2)*(1-(Δ+1)*x/2):=by
 unfold mode AdS4CFT3.GlobalSpectrum.prefactor
 rw [radial_poly]
 simp

theorem angular_one_mode(Δ x:ℝ):mode Δ 1 0 x=x^(1/2:ℝ)*(1-x)^(Δ/2):=by
 unfold mode AdS4CFT3.GlobalSpectrum.prefactor
 rw [angular_poly]
 simp

lemma radial_one_norm{L Δ:ℝ}(hL:0<L)(hΔ:2≤Δ):measuredKGnorm L Δ 0 1=L^3/(2*Δ):=by
 rw [(positive_measured_KGnorm hL hΔ 0 1).1]
 unfold omega closedNorm genericNorm
 norm_num
 have A:0<Δ:=by linarith
 have B:0<Δ+2:=by linarith
 rw [show 4+(Δ-1)-1=Δ+2 by ring,show 3+(Δ-1)-1=Δ+1 by ring,Gamma_add_one A.ne']
 norm_num
 field_simp [A.ne',B.ne',(Gamma_pos_of_pos A).ne'] <;> ring

lemma angular_one_norm{L Δ:ℝ}(hL:0<L)(hΔ:2≤Δ):measuredKGnorm L Δ 1 0=2*L^3/(Δ*(Δ-1)):=by
 rw [(positive_measured_KGnorm hL hΔ 1 0).1]
 unfold omega closedNorm
 rw [generic_norm_base (by norm_num) (by linarith) (by linarith)]
 norm_num
 have A:0<Δ:=by linarith
 have B:0<Δ-1:=by linarith
 have C:0<Δ+1:=by linarith
 rw [show 3+(Δ-1)=(Δ+1)+1 by ring,Gamma_add_one C.ne',Gamma_add_one A.ne',
   show Gamma Δ=(Δ-1)*Gamma (Δ-1) by convert Gamma_add_one B.ne' using 1 <;> congr 1 <;> ring]
 field_simp [A.ne',B.ne',C.ne',(Gamma_pos_of_pos B).ne']

#print axioms radial_one_mode
#print axioms angular_one_mode
#print axioms radial_one_norm
#print axioms angular_one_norm
end AdS5CFT4.Protected.GlobalQuartic.Excited
