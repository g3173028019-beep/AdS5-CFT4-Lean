import AdS5CFT4.Perturbative.DualHexagonWeights
/-! # Actual collinear boundary of the six-point dual polygon.
When x₀ lies on the null line from x₅ to x₁, the genuine determinant
of every interval from x₀ is affine in the line parameter. The
actual already constructed hexagon ratios then satisfy w=0 and
u+v=1 on the ordinary nonzero-denominator patch. No singular
momentum-twistor coordinate choice is needed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Dual
open Matrix
open scoped Matrix
theorem actual_det_affine (s:ℂ) (X Y:Mat):
    (s•X+(1-s)•Y).det=s*X.det+(1-s)*Y.det-s*(1-s)*(X-Y).det:=by
  simp [Matrix.det_fin_two]
  ring
theorem col_interval_symm (p:Polygon 6) (i j:ℕ):
    intervalDet p i j=intervalDet p j i:=by
  unfold intervalDet
  simp [Matrix.det_fin_two]
  ring
theorem actual_collinear_interval (p:Polygon 6) (s:ℂ)
    (H:p.x 0=s•p.x 5+(1-s)•p.x 1) (Z:intervalDet p 5 1=0) (j:ℕ):
    intervalDet p 0 j=s*intervalDet p 5 j+(1-s)*intervalDet p 1 j:=by
  unfold intervalDet at *
  rw [H,show s•p.x 5+(1-s)•p.x 1-p.x j=s•(p.x 5-p.x j)+(1-s)•(p.x 1-p.x j) by
    ext i k;simp;ring,actual_det_affine]
  have E:(p.x 5-p.x j)-(p.x 1-p.x j)=p.x 5-p.x 1:=by abel
  rw [E,Z,mul_zero,sub_zero]
theorem actual_hex_collinear (p:Polygon 6) (s:ℂ)
    (H:p.x 0=s•p.x 5+(1-s)•p.x 1) (Z:intervalDet p 5 1=0)
    (B03:intervalDet p 0 3≠0) (B25:intervalDet p 2 5≠0) (B14:intervalDet p 1 4≠0):
    hexU p 2=0∧hexU p 0+hexU p 1=1:=by
  have N12:intervalDet p 1 2=0:=actual_edges_null p 1 (by decide)
  have N45:intervalDet p 4 5=0:=actual_edges_null p 4 (by decide)
  have N54:intervalDet p 5 4=0:=(col_interval_symm p 5 4).trans N45
  have U:intervalDet p 0 2=s*intervalDet p 2 5:=by
    rw [actual_collinear_interval p s H Z 2,N12,mul_zero,add_zero,col_interval_symm p 5 2]
  have V:intervalDet p 4 0=(1-s)*intervalDet p 1 4:=by
    rw [col_interval_symm p 4 0,actual_collinear_interval p s H Z 4,N54,mul_zero,zero_add]
  have P:intervalDet p 0 3=s*intervalDet p 3 5+(1-s)*intervalDet p 1 3:=by
    rw [actual_collinear_interval p s H Z 3,col_interval_symm p 5 3]
  constructor
  · change intervalDet p 2 4*intervalDet p 5 1/(intervalDet p 2 5*intervalDet p 4 1)=0
    rw [Z,mul_zero,zero_div]
  · change intervalDet p 0 2*intervalDet p 3 5/(intervalDet p 0 3*intervalDet p 2 5)+
      intervalDet p 1 3*intervalDet p 4 0/(intervalDet p 1 4*intervalDet p 3 0)=1
    rw [U,V,col_interval_symm p 3 0]
    field_simp [B03,B25,B14]
    rw [P]
    ring
end AdS5CFT4.Perturbative.Dual
#print axioms AdS5CFT4.Perturbative.Dual.actual_hex_collinear
