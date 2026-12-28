import AdS5CFT4.Localization.DefectTopBasis
/-! Independent strong endpoint: arbitrary Hermite three-point selection.
The measured Gaussian integration by parts gives an exact recurrence
for the product of three monic Hermite polynomials. This is a real
integral identity and not a postulated free string vertex. -/
open Real Filter Polynomial
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DefectTopFunctional

def hermiteThree(n m r:ℕ):ℝ:=gaussian (hermiteR n*hermiteR m*hermiteR r)

theorem hermite_derivative(n:ℕ):(hermiteR n).derivative=C (n:ℝ)*hermiteR (n-1):=by
  cases n with
  | zero=>simp
  | succ n=>simpa [Nat.succ_eq_add_one] using hermiteR_lower n

theorem hermite_three_zero(m r:ℕ):hermiteThree 0 m r=if m=r then (m.factorial:ℝ) else 0:=by
  unfold hermiteThree
  simp only [hermiteR_zero,one_mul]
  change hermiteGram m r 0=_
  exact hermiteGram_zero_source m r

theorem hermite_three_rec(n m r:ℕ):hermiteThree (n+1) m r=
    (m:ℝ)*hermiteThree n (m-1) r+(r:ℝ)*hermiteThree n m (r-1):=by
  unfold hermiteThree
  change gaussianPoly (hermiteR (n+1)*hermiteR m*hermiteR r) 0=_
  rw [mul_assoc,hermiteRaise_pair,zero_mul,zero_add,derivative_mul,hermite_derivative,hermite_derivative,
    mul_add,gaussianPoly_add,
    show hermiteR n*(C (m:ℝ)*hermiteR (m-1)*hermiteR r)=C (m:ℝ)*(hermiteR n*hermiteR (m-1)*hermiteR r) by ring,
    show hermiteR n*(hermiteR m*(C (r:ℝ)*hermiteR (r-1)))=C (r:ℝ)*(hermiteR n*hermiteR m*hermiteR (r-1)) by ring,
    gaussianPoly_C_mul,gaussianPoly_C_mul]
  rfl

def outside(n m r:ℕ):Prop:=(n+m+r)%2=1 ∨ n>m+r ∨ m>n+r ∨ r>n+m

theorem hermite_three_selection(n m r:ℕ)(H:outside n m r):hermiteThree n m r=0:=by
  induction n generalizing m r with
  | zero =>
    rw [hermite_three_zero,if_neg (by unfold outside at H;omega)]
  | succ n ih =>
    rw [hermite_three_rec]
    have A:(m:ℝ)*hermiteThree n (m-1) r=0:=by
      by_cases M:m=0
      · simp [M]
      · have V:outside n (m-1) r:=by unfold outside at H ⊢;omega
        rw [ih _ _ V,mul_zero]
    have B:(r:ℝ)*hermiteThree n m (r-1)=0:=by
      by_cases R:r=0
      · simp [R]
      · have V:outside n m (r-1):=by unfold outside at H ⊢;omega
        rw [ih _ _ V,mul_zero]
    rw [A,B,zero_add]

def triFactor(k l s:ℕ):ℝ:=
  ((k+l).factorial:ℝ)*(k+s).factorial*(l+s).factorial/(k.factorial*l.factorial*s.factorial:ℝ)

theorem hermite_triangle_aux(n:ℕ):
    ∀k l s:ℕ,k+l=n→hermiteThree (k+l) (k+s) (l+s)=triFactor k l s:=by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k l s Q
    cases k with
    | zero =>
      cases l with
      | zero =>
        simp [hermite_three_zero,triFactor]
      | succ l =>
        rw [zero_add,zero_add,hermite_three_rec]
        have Z:(s:ℝ)*hermiteThree l (s-1) (l+1+s)=0:=by
          by_cases E:s=0
          · simp [E]
          · rw [hermite_three_selection _ _ _ (by unfold outside;omega),mul_zero]
        rw [Z,zero_add,show l+1+s-1=l+s by omega]
        have H:=ih l (by omega) 0 l s (by omega)
        simp only [zero_add] at H
        rw [H]
        unfold triFactor
        rw [show l+1+s=l+s+1 by omega]
        simp only [zero_add,Nat.factorial_zero,Nat.cast_one,one_mul,Nat.factorial_succ]
        push_cast
        field_simp <;> ring
    | succ k =>
      cases l with
      | zero =>
        rw [add_zero,zero_add,hermite_three_rec]
        have Z:(s:ℝ)*hermiteThree k (k+1+s) (s-1)=0:=by
          by_cases E:s=0
          · simp [E]
          · rw [hermite_three_selection _ _ _ (by unfold outside;omega),mul_zero]
        rw [Z,add_zero,show k+1+s-1=k+s by omega]
        have H:=ih k (by omega) k 0 s (by omega)
        simp only [add_zero,zero_add] at H
        rw [H]
        unfold triFactor
        rw [show k+1+s=k+s+1 by omega]
        simp only [add_zero,zero_add,Nat.factorial_zero,Nat.cast_one,mul_one,Nat.factorial_succ]
        push_cast
        field_simp <;> ring
      | succ l =>
        have E:k+1+(l+1)=k+l+1+1:=by omega
        rw [E,hermite_three_rec,show k+1+s-1=k+s by omega,show l+1+s-1=l+s by omega]
        have A:=ih (k+l+1) (by omega) k (l+1) s (by omega)
        have B:=ih (k+l+1) (by omega) (k+1) l s (by omega)
        rw [show k+l+1=k+(l+1) by omega,A,show k+(l+1)=k+1+l by omega,B]
        unfold triFactor
        rw [show k+1+(l+1)=k+l+1+1 by omega,show k+(l+1)=k+l+1 by omega,show k+1+l=k+l+1 by omega,
          show k+1+s=k+s+1 by omega,show l+1+s=l+s+1 by omega]
        simp only [Nat.factorial_succ]
        push_cast
        field_simp <;> ring

theorem hermite_triangle(k l s:ℕ):hermiteThree (k+l) (k+s) (l+s)=triFactor k l s:=
  hermite_triangle_aux (k+l) k l s rfl

theorem gaussian_three_formula(k l s:ℕ):three gaussian (k+l) (k+s) (l+s)=
    triFactor k l s/sqrt (((k+l).factorial:ℝ)*(k+s).factorial*(l+s).factorial):=by
  unfold three
  rw [gaussian_primary,gaussian_primary,gaussian_primary,gaussian_norm,gaussian_norm,gaussian_norm]
  exact congrArg (fun x:ℝ↦x/sqrt (((k+l).factorial:ℝ)*(k+s).factorial*(l+s).factorial)) (hermite_triangle k l s)

theorem gaussian_three_selection(n m r:ℕ)(H:outside n m r):three gaussian n m r=0:=by
  unfold three
  rw [gaussian_primary,gaussian_primary,gaussian_primary]
  change hermiteThree n m r / _=0
  rw [hermite_three_selection n m r H,zero_div]

theorem actual_strong_three(k l s:ℕ):
    Tendsto (fun L:ℝ↦three (E L (sqrt L)) (k+l) (k+s) (l+s)) atTop
      (𝓝 (triFactor k l s/sqrt (((k+l).factorial:ℝ)*(k+s).factorial*(l+s).factorial))):=by
  rw [←gaussian_three_formula]
  exact three_limit (fun L↦E L (sqrt L)) gaussian (fun _ P↦gaussian_positive P)
    strong_functional (k+l) (k+s) (l+s)

theorem actual_strong_selection(n m r:ℕ)(H:outside n m r):
    Tendsto (fun L:ℝ↦three (E L (sqrt L)) n m r) atTop (𝓝 0):=by
  rw [←gaussian_three_selection n m r H]
  exact three_limit (fun L↦E L (sqrt L)) gaussian (fun _ P↦gaussian_positive P)
    strong_functional n m r

theorem actual_strong_norm(n:ℕ):Tendsto (fun L:ℝ↦norm (E L (sqrt L)) n) atTop (𝓝 (n.factorial:ℝ)):=by
  rw [←gaussian_norm n]
  exact norm_limit (fun L↦E L (sqrt L)) gaussian (fun _ P↦gaussian_positive P) strong_functional n

#print axioms hermite_three_selection
#print axioms hermite_triangle
#print axioms actual_strong_three
end AdS5CFT4.Localization.DefectTopFunctional
