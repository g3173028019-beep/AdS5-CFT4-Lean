import AdS5CFT4.Localization.TwistedBetheRegular
import AdS5CFT4.Localization.TwistedBetheSU2Sectors
/-! Nonvacuous regular physical example: all three SU(2)
half-period sectors at the balanced chemical potentials δ_a=1/3
have no theta denominators or numerators on the lattice, for
every Imτ>0. This is separate from determinant nonvanishing. -/
noncomputable section
open Complex Finset
namespace AdS5CFT4.Localization.TwistedBethe
def thirds:Fin 3→ℂ:=fun _↦1/3
theorem thirds_balance:(∑a,thirds a)=1:=by norm_num [thirds,Fin.sum_univ_three]
theorem lattice_coord {τ:ℂ}(T:0<τ.im){x y:ℝ}{a b:ℤ}
    (E:(x:ℂ)+(y:ℂ)*τ=(a:ℂ)+(b:ℂ)*τ):x=(a:ℝ) ∧ y=(b:ℝ):=by
  have H:=congrArg Complex.im E
  simp at H
  have Y:y=(b:ℝ):=H.resolve_right T.ne'
  have V:=congrArg Complex.re E
  simp [Y] at V
  exact ⟨V,Y⟩
theorem frac_noninteger {x:ℝ}(X:0<x∧x<1)(a:ℤ):x≠(a:ℝ):=by
  intro E
  have A:(0:ℤ)<a:=by exact_mod_cast (show (0:ℝ)<(a:ℝ) by rw [←E];exact X.1)
  have B:a<1:=by exact_mod_cast (show (a:ℝ)<1 by rw [←E];exact X.2)
  omega
theorem neg_frac_noninteger {x:ℝ}(X: -1<x∧x<0)(a:ℤ):x≠(a:ℝ):=by
  intro E
  have A:(-1:ℤ)<a:=by exact_mod_cast (show (-1:ℝ)<(a:ℝ) by rw [←E];exact X.1)
  have B:a<0:=by exact_mod_cast (show (a:ℝ)<0 by rw [←E];exact X.2)
  omega
theorem thirds_regular {τ:ℂ}(T:0<τ.im)(k:Fin 3):nonpole τ thirds (separation τ k):=by
  intro c
  constructor <;> apply theta_nonzero_lattice T <;> intro a b E <;> fin_cases k
  · have A:(5/6:ℝ)=a:=(lattice_coord T (x:=5/6) (y:=0) (a:=a) (b:=b)
      (by push_cast;norm_num [thirds,separation] at E ⊢;linear_combination E)).1
    exact frac_noninteger (by norm_num) a A
  · have B:(1/2:ℝ)=b:=(lattice_coord T (x:=1/3) (y:=1/2) (a:=a) (b:=b)
      (by push_cast;simp [thirds,separation] at E;linear_combination E)).2
    exact frac_noninteger (by norm_num) b B
  · have B:(1/2:ℝ)=b:=(lattice_coord T (x:=5/6) (y:=1/2) (a:=a) (b:=b)
      (by push_cast;simp [thirds,separation] at E;linear_combination E)).2
    exact frac_noninteger (by norm_num) b B
  · have A:(-1/6:ℝ)=a:=(lattice_coord T (x:=-1/6) (y:=0) (a:=a) (b:=b)
      (by push_cast;norm_num [thirds,separation] at E ⊢;linear_combination E)).1
    exact neg_frac_noninteger (by norm_num) a A
  · have B:(-1/2:ℝ)=b:=(lattice_coord T (x:=1/3) (y:=-1/2) (a:=a) (b:=b)
      (by push_cast;simp [thirds,separation] at E;linear_combination E)).2
    exact neg_frac_noninteger (by norm_num) b B
  · have B:(-1/2:ℝ)=b:=(lattice_coord T (x:=-1/6) (y:=-1/2) (a:=a) (b:=b)
      (by push_cast;simp [thirds,separation] at E;linear_combination E)).2
    exact neg_frac_noninteger (by norm_num) b B
theorem actual_thirds {τ:ℂ}(T:0<τ.im)(k:Fin 3):
    q0 τ thirds (separation τ k/2) (multiplierCoord τ thirds k)=1 ∧
    q1 τ thirds (separation τ k/2) (multiplierCoord τ thirds k)=1 ∧
    (jac τ thirds (separation τ k/2) (multiplierCoord τ thirds k)).det=
      -8*(Real.pi:ℂ)*Complex.I*L τ thirds (separation τ k):=
    selected_jacobian T thirds thirds_balance k (thirds_regular T k)
#print axioms actual_thirds
end AdS5CFT4.Localization.TwistedBethe
