import AdS5CFT4.Moduli.D3GlobalCurvatureFrame
/-! A uniform explicit (conservative) Riemann component estimate
from the verified frame-normalized connection jet and products.
Its constant is independent of the geometry's center number. -/
noncomputable section
namespace AdS5CFT4.Moduli.Warp
open Real Ix Finset
open scoped BigOperators

theorem abs_eta_bound(i:Fin 4):|η i|=1:=by
  unfold η;split <;>norm_num
theorem abs_etam_bound(i j:Fin 4):|ηm i j|≤1:=by
  unfold ηm;split <;>simp [abs_eta_bound]
theorem abs_kd_bound {n:ℕ}(i j:Fin n):|kd i j|≤1:=by
  unfold kd;split <;>norm_num

theorem abs_coeff_mul {a v B:ℝ}(ha:|a|≤1)(hv:|v|≤B):
    |a*v|≤B:=by
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans (by simpa using hv)

theorem Gamma_abs_bound(u:Der){B:ℝ}(Bp:0≤B)(ub:∀a,|u a|≤B)(k i j:Ix):
    |Γ 1 u k i j|≤3*B:=by
  have C {n:ℕ}(i j:Fin n)(a:Fin 6):|kd i j*u a|≤B:=abs_coeff_mul (abs_kd_bound _ _) (ub _)
  have E(i j:Fin 4)(a:Fin 6):|ηm i j*u a|≤B:=abs_coeff_mul (abs_etam_bound _ _) (ub _)
  cases k with
  | p k=>
    cases i with
    | p i=>
      cases j with
      | p j=> simpa [Γ] using (show 0≤3*B by positivity)
      | t j=> simpa [Γ,neg_mul] using (C k i j).trans (show B≤3*B by linarith)
    | t i=>
      cases j with
      | p j=> simpa [Γ,neg_mul] using (C k j i).trans (show B≤3*B by linarith)
      | t j=> simpa [Γ] using (show 0≤3*B by positivity)
  | t k=>
    cases i with
    | p i=>
      cases j with
      | p j=>simpa [Γ] using (E i j k).trans (show B≤3*B by linarith)
      | t j=>simpa [Γ] using (show 0≤3*B by positivity)
    | t i=>
      cases j with
      | p j=>simpa [Γ] using (show 0≤3*B by positivity)
      | t j=>
        simp only [Γ]
        have J:=(abs_sub (kd k i*u j+kd k j*u i) (kd i j*u k)).trans
          (add_le_add (abs_add_le _ _) le_rfl)
        exact J.trans (by linarith [C k i j,C k j i,C i j k])

theorem dGamma_abs_bound(u:Der)(D:Hess){B F:ℝ}(Bp:0≤B)(Fp:0≤F)(ub:∀a,|u a|≤B)
    (db:∀a b,|D a b|≤F)(r k i j:Ix):
    |dΓ 1 u D r k i j|≤3*F+4*B^2:=by
  have C {n:ℕ}(i j:Fin n)(a b:Fin 6):|kd i j*D a b|≤F:=abs_coeff_mul (abs_kd_bound _ _) (db _ _)
  have P(a b:Fin 6):|4*u a*u b|≤4*B^2:=by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(4:ℝ)),pow_two]
    have J:=mul_le_mul (ub a) (ub b) (abs_nonneg _) Bp
    nlinarith
  have M(a b:Fin 6):|D a b-4*u b*u a|≤F+4*B^2:=
    (abs_sub _ _).trans (add_le_add (db _ _) (P _ _))
  cases r with
  | p r=>simp [dΓ];positivity
  | t r=>
    have Z:0≤3*F+4*B^2:=by positivity
    have F1:F≤3*F+4*B^2:=by nlinarith [sq_nonneg B]
    have F2:F+4*B^2≤3*F+4*B^2:=by linarith
    cases k with
    | p k=>
      cases i with
      | p i=>
        cases j with
        | p j=>simpa [dΓ] using Z
        | t j=>simpa [dΓ,neg_mul] using (C k i j r).trans F1
      | t i=>
        cases j with
        | p j=>simpa [dΓ,neg_mul] using (C k j i r).trans F1
        | t j=>simpa [dΓ] using Z
    | t k=>
      cases i with
      | p i=>
        cases j with
        | p j=>simpa [dΓ] using (abs_coeff_mul (abs_etam_bound i j) (M k r)).trans F2
        | t j=>simpa [dΓ] using Z
      | t i=>
        cases j with
        | p j=>simpa [dΓ] using Z
        | t j=>
          simp only [dΓ]
          have J:=(abs_sub (kd k i*D j r+kd k j*D i r) (kd i j*D k r)).trans
            (add_le_add (abs_add_le _ _) le_rfl)
          exact J.trans (by nlinarith [C k i j r,C k j i r,C i j k r,sq_nonneg B])

theorem tot_abs_bound(f:Ix→ℝ){C:ℝ}(hb:∀i,|f i|≤C):|tot f|≤10*C:=by
  unfold tot
  calc
    _≤ |∑i:Fin 4,f (p i)| + |∑j:Fin 6,f (t j)|:=abs_add_le _ _
    _≤ (∑i:Fin 4,|f (p i)|)+(∑j:Fin 6,|f (t j)|):=
      add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _)
    _≤ (∑_:Fin 4,C)+(∑_:Fin 6,C):=
      add_le_add (sum_le_sum (fun i _=>hb _)) (sum_le_sum (fun j _=>hb _))
    _=_:=by simp;ring

theorem algebraRiemann_abs_bound(u:Der)(D:Hess){B F:ℝ}(Bp:0≤B)(Fp:0≤F)(ub:∀a,|u a|≤B)
    (db:∀a b,|D a b|≤F)(k i r s:Ix):
    |algebraRiemann u D k i r s|≤6*F+188*B^2:=by
  have P(r s:Ix):|tot (fun l=>Γ 1 u k l r*Γ 1 u l i s)|≤90*B^2:=by
    have J:∀l,|Γ 1 u k l r*Γ 1 u l i s|≤9*B^2:=by
      intro l
      rw [abs_mul]
      calc
        _≤3*B*(3*B):=mul_le_mul (Gamma_abs_bound u Bp ub _ _ _)
          (Gamma_abs_bound u Bp ub _ _ _) (abs_nonneg _) (by positivity)
        _=_:=by ring
    convert tot_abs_bound _ J using 1 <;>ring
  have A:=dGamma_abs_bound u D Bp Fp ub db r k i s
  have C:=dGamma_abs_bound u D Bp Fp ub db s k i r
  unfold algebraRiemann
  calc
    _≤ |dΓ 1 u D r k i s-dΓ 1 u D s k i r+tot (fun l=>Γ 1 u k l r*Γ 1 u l i s)| +
      |tot (fun l=>Γ 1 u k l s*Γ 1 u l i r)|:=abs_sub _ _
    _≤ (|dΓ 1 u D r k i s-dΓ 1 u D s k i r|+|tot (fun l=>Γ 1 u k l r*Γ 1 u l i s)|)+
      |tot (fun l=>Γ 1 u k l s*Γ 1 u l i r)|:=add_le_add (abs_add_le _ _) le_rfl
    _≤ (|dΓ 1 u D r k i s|+|dΓ 1 u D s k i r|+|tot (fun l=>Γ 1 u k l r*Γ 1 u l i s)|)+
      |tot (fun l=>Γ 1 u k l s*Γ 1 u l i r)|:=by gcongr;exact abs_sub _ _
    _≤ _:=by linarith [P r s,P s r]

#print axioms Gamma_abs_bound
#print axioms dGamma_abs_bound
#print axioms algebraRiemann_abs_bound
end AdS5CFT4.Moduli.Warp
