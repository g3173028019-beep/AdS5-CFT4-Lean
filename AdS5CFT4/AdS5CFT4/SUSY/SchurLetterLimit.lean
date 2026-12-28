import AdS5CFT4.SUSY.IndexLetterTrace
/-! The Schur specialization of the original 4d N=4 letter trace.
Beem et al. arXiv:1312.5344, equations (5.70) and §3.4.
Take Y₁=t a, Y₂=t/a, Y₃=p, q=t²; then the redundant angular
fugacity cancels identically. A positive power of t has weight 1/2
in 2d. The two bosonic letters are a symplectic doublet and the
negative weight-t² letters are the small bc ghost algebra. -/
noncomputable section
namespace AdS5CFT4.SUSY.Schur
open OneLetter
open Finset
def Y(p t a:ℂ):Fin 3→ℂ:=![t*a,t/a,p]
theorem balanced(p t a:ℂ)(A:a≠0):Y p t a 0*Y p t a 1*Y p t a 2=p*t^2:=by
  simp [Y];field_simp [A] <;>ring
def bosons(t a:ℂ):ℂ:=t*(a+a⁻¹)/(1-t^2)
def ghosts(t:ℂ):ℂ:= -2*t^2/(1-t^2)
theorem physical_schur(p t a:ℂ)(P:1-p≠0)(T:1-t^2≠0)(A:a≠0):
    f p (t^2) (Y p t a)=bosons t a+ghosts t:=by
  have K:=OneLetter.factor (p:=p) (q:=t^2) (Y:=Y p t a)
    (by intro h;apply P;simp [h]) (by intro h;apply T;simp [h]) (balanced p t a A)
  calc f p (t^2) (Y p t a)=1-(1-Y p t a 0)*(1-Y p t a 1)*(1-Y p t a 2)/((1-p)*(1-t^2)):=by linear_combination -K
       _=_:=by simp [Y,bosons,ghosts];field_simp [P,T,A] <;>ring
/-- One actual oscillator derivative tower for a Schur letter of weight h
in t-units. Formal Laurent OPEs and BRST cohomology are separate. -/
def tower(t a:ℂ)(h:ℕ):ℂ:=∑' n:ℕ,a*t^h*(t^2)^n
lemma tower_read {t a:ℂ}(ht:‖t‖<1)(h:ℕ):tower t a h=a*t^h/(1-t^2):=by
  have H:‖t^2‖<1:=by rw [norm_pow];nlinarith [mul_nonneg (norm_nonneg t) (sub_nonneg.mpr ht.le)]
  unfold tower;rw [tsum_mul_left,tsum_geometric_of_norm_lt_one H,div_eq_mul_inv]
theorem oscillator_identity {t a:ℂ}(ht:‖t‖<1):
    tower t a 1+tower t a⁻¹ 1-tower t 1 2-tower t 1 2=bosons t a+ghosts t:=by
  simp_rw [tower_read ht]
  unfold bosons ghosts;ring
#print axioms physical_schur
#print axioms oscillator_identity
end AdS5CFT4.SUSY.Schur
