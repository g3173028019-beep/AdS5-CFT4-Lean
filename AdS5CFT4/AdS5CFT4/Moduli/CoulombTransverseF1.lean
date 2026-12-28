import AdS5CFT4.Moduli.CoulombMovingF1Geometry
/-! Actual straight interpolated string between moving transverse
probe endpoints in a FIXED static, regular D3 metric. Unlike the
parallel spacetime boost, the transverse velocity perpendicular
to the instantaneous segment controls its Lorentzian pullback.
No assumed solution of the full moving-endpoint string equations. -/
noncomputable section
namespace AdS5CFT4.Moduli.TransverseF1
open Real Matrix MeasureTheory Set
open scoped Matrix BigOperators

def tTan:FourTangent:=![1,0,0,0]
def parallelTan(i:Fin 2):FourTangent:=if i=0 then tTan else 0
def transverseTan(v d:D3Transverse)(i:Fin 2):D3Transverse:=if i=0 then v else d
def gram(H:ℝ)(v d:D3Transverse):Matrix (Fin 2) (Fin 2) ℝ:=
  fun i j=>d3MetricPair H (parallelTan i) (parallelTan j) (transverseTan v d i) (transverseTan v d j)

theorem gram_entries(H:ℝ)(v d:D3Transverse):gram H v d=!![-(sqrt H)⁻¹+sqrt H*‖v‖^2,
    sqrt H*inner ℝ v d;sqrt H*inner ℝ v d,sqrt H*‖d‖^2]:=by
  ext i j;fin_cases i <;>fin_cases j <;>
    simp [gram,d3MetricPair,parallelTan,transverseTan,tTan,minkowski4,Fin.sum_univ_four,
      real_inner_self_eq_norm_sq,real_inner_comm]

theorem actual_det {H:ℝ}(Hp:0<H)(v d:D3Transverse):
    -(gram H v d).det=‖d‖^2*(1-H*‖v‖^2)+H*(inner ℝ v d)^2:=by
  rw [gram_entries,Matrix.det_fin_two_of]
  calc
    _=‖d‖^2-(sqrt H)^2*‖v‖^2*‖d‖^2+(sqrt H)^2*(inner ℝ v d)^2:=by
      field_simp [(sqrt_pos.mpr Hp).ne'] <;>ring
    _=_:=by rw [sq_sqrt Hp.le];ring

def perp(v d:D3Transverse):D3Transverse:=v-(inner ℝ v d/‖d‖^2) • d

theorem perpendicular_square(v d:D3Transverse)(dn:d≠0):
    ‖d‖^2*‖perp v d‖^2=‖d‖^2*‖v‖^2-(inner ℝ v d)^2:=by
  unfold perp
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp [(norm_pos_iff.mpr dn).ne'] <;>ring

theorem determinant_perp {H:ℝ}(Hp:0<H)(v d:D3Transverse)(dn:d≠0):
    -(gram H v d).det=‖d‖^2*(1-H*‖perp v d‖^2):=by
  rw [actual_det Hp]
  have E:=perpendicular_square v d dn
  calc
    _=‖d‖^2-H*(‖d‖^2*‖v‖^2-(inner ℝ v d)^2):=by ring
    _=_:=by rw [←E];ring

theorem regular_lorentz_iff {H:ℝ}(Hp:0<H)(v d:D3Transverse)(dn:d≠0):
    0< -(gram H v d).det ↔ H*‖perp v d‖^2<1:=by
  rw [determinant_perp Hp v d dn]
  exact (mul_pos_iff_of_pos_left (sq_pos_of_pos (norm_pos_iff.mpr dn))).trans sub_pos

theorem collinear_speed {H:ℝ}(Hp:0<H)(c:ℝ)(d:D3Transverse):
    sqrt (-(gram H (c • d) d).det)=‖d‖:=by
  rw [actual_det Hp,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,real_inner_self_eq_norm_sq]
  rw [show ‖d‖^2*(1-H*(c^2*‖d‖^2))+H*(c*‖d‖^2)^2=‖d‖^2 by ring,sqrt_sq (norm_nonneg _)]

def embedding(A B:ℝ→D3Transverse)(t s:ℝ):D3Transverse:=AffineMap.lineMap (A t) (B t) s
def velocity(va vb:D3Transverse)(s:ℝ):D3Transverse:=(1-s) • va+s • vb

theorem actual_embedding_jet {A B:ℝ→D3Transverse}{t:ℝ}{va vb:D3Transverse}
    (DA:HasDerivAt A va t)(DB:HasDerivAt B vb t)(s:ℝ):
    HasDerivAt (fun r=>embedding A B r s) (velocity va vb s) t ∧
    HasDerivAt (embedding A B t) (B t-A t) s:=by
  refine ⟨?_,straight_has_velocity (A t) (B t) s⟩
  simpa [embedding,AffineMap.lineMap_apply_module,velocity] using
    (DA.const_smul (1-s)).fun_add (DB.const_smul s)

def actual_slice_lag(α:ℝ)(H:ℝ→ℝ)(a b va vb:D3Transverse):ℝ:=
    -stringTension α*∫s in (0:ℝ)..1,sqrt (-(gram (H s) (velocity va vb s) (b-a)).det)

theorem collinear_breathing_action(α:ℝ)(H:ℝ→ℝ)(a b:D3Transverse)(ca cb:ℝ)
    (reg:∀s∈Icc (0:ℝ) 1,0<H s):
    actual_slice_lag α H a b (ca • (b-a)) (cb • (b-a))= -stringTension α*‖b-a‖:=by
  unfold actual_slice_lag
  have E:(∫s in (0:ℝ)..1,sqrt (-(gram (H s) (velocity (ca • (b-a)) (cb • (b-a)) s) (b-a)).det))=
      ∫_s in (0:ℝ)..1,‖b-a‖:=by
    apply intervalIntegral.integral_congr
    intro s hs
    have h:0<H s:=reg s (by simpa [uIcc_of_le zero_le_one] using hs)
    have J:velocity (ca • (b-a)) (cb • (b-a)) s=((1-s)*ca+s*cb) • (b-a):=by
      unfold velocity;rw [smul_smul,smul_smul,add_smul]
    change sqrt (-(gram (H s) (velocity (ca • (b-a)) (cb • (b-a)) s) (b-a)).det)=‖b-a‖
    rw [J,collinear_speed h]
  rw [E,intervalIntegral.integral_const];simp

#print axioms actual_det
#print axioms determinant_perp
#print axioms actual_embedding_jet
#print axioms collinear_breathing_action
end AdS5CFT4.Moduli.TransverseF1
