import AdS5CFT4.Gauge.RNHelicalExteriorPhysical
/-! Refine the exact global no-growth region beyond q²≤1:
the shifted determinant bracket is concave in x=u², so its
endpoint at x=1 alone gives a sufficient criterion at any T>0.
The uncovered region is only a finite co-helical momentum band. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNHelicalExterior
open Real Complex Set
def horizonBracket(q k:ℝ):ℝ:=k^2-4*q*k+8-4*q^2
theorem bracket_split(q k u:ℝ):
    k^2*(k^2+u^2*A q k)-u^4*(b q k)^2=
      k^2*((1-u^2)*k^2+u^2*horizonBracket q k+12*q^2*u^2*(1-u^2)):=by
  rw [b_sq]
  unfold A horizonBracket
  ring
theorem det_band{q k u:ℝ}(hk:k≠0)(h:0≤horizonBracket q k)(hu:u∈exterior):
    0<k^2*(k^2+u^2*A q k)-u^4*(b q k)^2:=by
  have U:0<1-u^2:=sub_pos.mpr (pow_lt_one₀ hu.1.le hu.2 (by norm_num))
  have K:=sq_pos_of_ne_zero hk
  rw [bracket_split]
  exact mul_pos K (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (mul_pos U K) (mul_nonneg (sq_nonneg u) h)) (by positivity))
theorem branch_band{q k u:ℝ}(hk:k≠0)(h:0≤horizonBracket q k)(hu:u∈exterior):
    0<k^2+u^2*lamplus q k∧0<k^2+u^2*lamminus q k:=by
  have Det:=det_band hk h hu
  have k2:=sq_pos_of_ne_zero hk
  have diag:0<k^2+u^2*A q k:=by
    have M:0≤u^4*(b q k)^2:=by positivity
    have N:0<k^2*(k^2+u^2*A q k):=by linarith only [Det,M]
    exact (mul_pos_iff_of_pos_left k2).mp N
  have Trace:0<(k^2+u^2*lamplus q k)+(k^2+u^2*lamminus q k):=by rw [lampot_trace];linarith
  have Prod:0<(k^2+u^2*lamplus q k)*(k^2+u^2*lamminus q k):=by rw [lampot_product];exact Det
  rcases mul_pos_iff.mp Prod with H|H
  · exact H
  · exfalso;linarith [H.1,H.2]
theorem opposite_helicity{q k:ℝ}(hA:q^2<2)(h:q*k≤0):0≤horizonBracket q k:=by
  unfold horizonBracket
  nlinarith only [hA,h,sq_nonneg k]
theorem momentum_band(q k:ℝ):horizonBracket q k=(k-2*q)^2-8*(q^2-1):=by
  unfold horizonBracket;ring
theorem outside_band{q k:ℝ}(h:8*(q^2-1)≤(k-2*q)^2):0≤horizonBracket q k:=by
  rw [momentum_band];linarith
theorem pair_no_growth_band(q k:ℝ)(hk:k≠0)(hA:q^2<2)(h:0≤horizonBracket q k)
    {s:ℂ}(hs:0<s.re)(X Y:HelicalField q k hk s)(R:Rows q k hk s X Y):
    ∀u∈exterior,X.U u=0∧Y.U u=0:=by
  by_cases hq:q=0
  · exact pair_no_growth q k hk (by simp [hq]) hs X Y R
  have B0:(b q k:ℂ)≠0:=by
    apply ofReal_ne_zero.mpr
    unfold b
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Real.sqrt_ne_zero'.mpr (by norm_num))) hq) hk
  have G:(lamplus q k:ℂ)-(lamminus q k:ℂ)≠0:=by exact_mod_cast (lamgap hq hk).ne'
  have Xp:=projection_zero q k (lamplus q k) hk hA hs X Y R (lamroot_plus q k)
    (fun u hu=>(branch_band hk h hu).1)
  have Xm:=projection_zero q k (lamminus q k) hk hA hs X Y R (lamroot_minus q k)
    (fun u hu=>(branch_band hk h hu).2)
  intro u hu
  have E:((lamplus q k:ℂ)-(lamminus q k:ℂ))*X.U u=0:=by
    linear_combination Xp u hu-Xm u hu
  have F0:X.U u=0:=(mul_eq_zero.mp E).resolve_left G
  have E2:=Xp u hu
  rw [F0,mul_zero,zero_add] at E2
  exact ⟨F0,(mul_eq_zero.mp E2).resolve_left B0⟩
theorem physical_no_growth_band(q k:ℝ)(hk:k≠0)(hA:q^2<2)(h:0≤horizonBracket q k)
    {s:ℂ}(hs:0<s.re)(X Y:HelicalField q k hk s)(R:PhysicalRows q k hk s X Y):
    ∀u∈exterior,φfield q k hk s X u=0∧ψfield q k hk s X Y u=0:=by
  intro u hu
  obtain ⟨X0,Y0⟩:=pair_no_growth_band q k hk hA h hs X Y (literal_to_matrix q k hk s X Y R) u hu
  simp [φfield,ψfield,ξfield,l0,X0,Y0]
theorem true_remaining_band(q k:ℝ)(hk:k≠0)(hA:q^2<2)
    {s:ℂ}(hs:0<s.re)(X Y:HelicalField q k hk s)(R:PhysicalRows q k hk s X Y)
    (nonzero:∃u∈exterior,φfield q k hk s X u≠0∨ψfield q k hk s X Y u≠0):
    1<q^2∧0<q*k∧(k-2*q)^2<8*(q^2-1):=by
  have H:horizonBracket q k<0:=by
    by_contra! N
    obtain ⟨u,hu,H⟩:=nonzero
    have C:=physical_no_growth_band q k hk hA N hs X Y R u hu
    exact H.elim (fun h=>h C.1) (fun h=>h C.2)
  have E:(k-2*q)^2<8*(q^2-1):=by rw [momentum_band] at H;linarith
  have K:1<q^2:=by nlinarith only [E,sq_nonneg (k-2*q)]
  have O:0<q*k:=by
    by_contra! N
    exact (not_le_of_gt H) (opposite_helicity hA N)
  exact ⟨K,O,E⟩
#print axioms physical_no_growth_band
#print axioms true_remaining_band
end AdS5CFT4.Gauge.RNHelicalExterior
