import AdS5CFT4.Localization.D3Electric
/-! # Electric open-string metric of the symmetric Wilson D3
In a local orthonormal frame of unit AdS₂×unit S², remove the
overall L² from the induced metric and flux. On the noncollapsed
saddle the electric component is E=cosh u, since the fixed-charge
field in D3Electric is 1/cosh u, κ=sinh u>0.
The actual Lorentzian matrix g+F and symmetric inverse are computed,
not an assumption that fluctuations see the closed-string metric.
Compare Faraggi–Pando Zayas, arXiv:1101.5145, sec. 3.
-/
noncomputable section
open Matrix Real
open scoped Matrix
namespace AdS5CFT4.Localization.D3Open

abbrev M:=Matrix (Fin 4) (Fin 4) ℝ
def eta:M:=!![-1,0,0,0;0,1,0,0;0,0,1,0;0,0,0,1]
def closed(c s:ℝ):M:=!![-c^2,0,0,0;0,c^2,0,0;0,0,s^2,0;0,0,0,s^2]
def closedInv(c s:ℝ):M:=!![-1/c^2,0,0,0;0,1/c^2,0,0;0,0,1/s^2,0;0,0,0,1/s^2]
def flux(c:ℝ):M:=!![0,c,0,0;-c,0,0,0;0,0,0,0;0,0,0,0]
def raw(c s:ℝ):M:=closed c s+flux c
def openMetric(c s:ℝ):M:=closed c s-flux c*closedInv c s*flux c
def rawInv(c s:ℝ):M:=!![-1/s^2,1/(c*s^2),0,0;-1/(c*s^2),1/s^2,0,0;
  0,0,1/s^2,0;0,0,0,1/s^2]
theorem normalized_electric {u:ℝ}(U:0 < u):
    cosh u^2*WilsonD3.field u (sinh u)=cosh u:=by
  rw [WilsonD3.field,WilsonD3.saddle_amplitude U.le]
  field_simp [(cosh_pos u).ne',(sinh_pos_iff.mpr U).ne']
theorem metric_inverse{c s:ℝ}(C:c≠0)(S:s≠0):closed c s*closedInv c s=1:=by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [closed,closedInv,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;> field_simp [C,S]
theorem actual_open_metric {c s:ℝ}(C:c≠0)(H:c^2-s^2=1):
    openMetric c s=s^2 • eta:=by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [openMetric,closed,closedInv,flux,eta,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    field_simp [C] <;> nlinarith
theorem raw_inverse {c s:ℝ}(C:c≠0)(S:s≠0)(H:c^2-s^2=1):
    raw c s*rawInv c s=1:=by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [raw,closed,rawInv,flux,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;>
    field_simp [C,S] <;> nlinarith
theorem symmetric_inverse(c s:ℝ): (1/2:ℝ) • (rawInv c s+(rawInv c s)ᵀ)=(1/s^2) • eta:=by
  ext i j
  change (1/2:ℝ)*(rawInv c s i j+rawInv c s j i)=(1/s^2)*eta i j
  fin_cases i <;> fin_cases j <;> simp [rawInv,eta] <;> ring

theorem reindex_actual(u:ℝ):
    Matrix.reindex finSumFinEquiv finSumFinEquiv (WilsonD3.wrapped 1 1 u (π/2) (cosh u))=
      raw (cosh u) (sinh u):=by
  have E0:(finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm 0=Sum.inl 0:=by decide
  have E1:(finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm 1=Sum.inl 1:=by decide
  have E2:(finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm 2=Sum.inr 0:=by decide
  have E3:(finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm 3=Sum.inr 1:=by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply,Matrix.submatrix_apply,E0,E1,E2,E3,WilsonD3.wrapped,
      WilsonD3.electric,WilsonD3.sphere,raw,closed,flux,Real.sin_pi_div_two]
theorem actual_det(u:ℝ):-(raw (cosh u) (sinh u)).det=cosh u^2*sinh u^6:=by
  rw [←reindex_actual,Matrix.det_reindex_self,WilsonD3.determinant,Real.sin_pi_div_two]
  rw [show cosh u^4=(cosh u^2)^2 by ring,cosh_sq']
  ring 
theorem actual_volume{u:ℝ}(U:0 < u):sqrt (-(raw (cosh u) (sinh u)).det)=cosh u*sinh u^3:=by
  rw [actual_det]
  have S:=sinh_pos_iff.mpr U
  have C:=cosh_pos u
  apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity : 0≤cosh u*sinh u^3)).mpr
  ring
theorem actual_open_radius {u:ℝ}(U:0 < u):
    openMetric (cosh u) (sinh u)=sinh u^2 • eta:=
  actual_open_metric (cosh_pos u).ne' (cosh_sq_sub_sinh_sq u)
#print axioms actual_open_radius
#print axioms raw_inverse
#print axioms symmetric_inverse
#print axioms actual_volume
end AdS5CFT4.Localization.D3Open
