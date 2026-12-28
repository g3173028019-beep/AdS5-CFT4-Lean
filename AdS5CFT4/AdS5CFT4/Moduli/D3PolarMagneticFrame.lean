import AdS5CFT4.Moduli.D3MagneticBianchi
import Mathlib.Analysis.Calculus.Gradient.Basic

/-! Evaluate the physical canonical magnetic D3 five-form −i_gradH vol₆
in any positively oriented orthonormal angular/radial frame. Row 0
is the radial vector; an angular velocity carries a factor r. The
five-sphere volume and all five mixed RR components are kept. -/
noncomputable section
set_option maxRecDepth 5000
namespace AdS5CFT4.Moduli.Multipoles.Mode
open Matrix Real
open scoped BigOperators Gradient
open AdS5CFT4.Moduli.Multi
abbrev TowerFrame:=OrthonormalBasis (Fin 6) ℝ D3Transverse
def rows(e:TowerFrame):Matrix (Fin 6) (Fin 6) ℝ:=fun i j↦e i j
def radialWeight (r:ℝ)(i:Fin 6):ℝ:=if i=0 then 1 else r
def polarRows(e:TowerFrame)(r:ℝ)(i:Fin 6):C6:=radialWeight r i • rows e i
theorem omit_weight (r:ℝ)(i:Fin 6):
    ∏j:Fin 5,radialWeight r (i.succAbove j)=if i=0 then r^5 else r^4 :=by
  fin_cases i <;> simp [radialWeight,Fin.prod_univ_succ,Fin.succAbove] <;> norm_num <;> ring

theorem row_expansion (e:TowerFrame)(v:D3Transverse):
    (fun j↦v j)=∑a,inner ℝ (e a) v • rows e a :=by
  funext j
  have c:=congrArg (fun w:D3Transverse↦w j) (e.sum_repr' v)
  simpa [rows,WithLp.ofLp_sum,PiLp.smul_apply,Finset.sum_apply] using c.symm

theorem scale_omitted (B:Fin 6→C6)(W:C6 [⋀^Fin 5]→L[ℝ] ℝ)(i:Fin 6)(r:ℝ):
    W (i.removeNth (fun j↦radialWeight r j • B j))=
      (if i=0 then r^5 else r^4)*W (i.removeNth B) :=by
  have sc:=W.map_smul_univ (fun j↦radialWeight r (i.succAbove j)) (i.removeNth B)
  change W (fun j↦radialWeight r (i.succAbove j) • B (i.succAbove j))=_
  exact (sc.trans (by rw [omit_weight r i,smul_eq_mul]))

theorem det_insert (B:Matrix (Fin 6) (Fin 6) ℝ) (c:Fin 6→ℝ) (i:Fin 6):
    vol6 (Function.update (fun j↦B j) i (∑a,c a • B a))=c i*B.det := by
  rw [chartVolume_apply]; change (B.updateRow i (∑a,c a • B a)).det=_
  rw [Matrix.det_updateRow_sum,smul_eq_mul]

theorem magnetic_basis (B:Matrix (Fin 6) (Fin 6) ℝ)(c:Fin 6→ℝ)(i:Fin 6) :
    vol6.curryLeft (∑a,c a • B a) (i.removeNth (fun a↦B a))=(-1:ℝ)^i.val*(c i*B.det) :=by
  rw [ContinuousAlternatingMap.curryLeft_apply_apply,←vol6.neg_one_pow_smul_map_insertNth,
    Fin.insertNth_removeNth,det_insert]
  simp

theorem pullback_mag (B:Matrix (Fin 6) (Fin 6) ℝ) (v:C6)(c:Fin 6→ℝ)
    (expansion:v=∑a,c a • B a)(o:B.det=1)(r:ℝ)(i:Fin 6):
    -(vol6.curryLeft v (fun j:Fin 5↦radialWeight r (i.succAbove j) • B (i.succAbove j))) =
      -((-1:ℝ)^i.val)*(if i=0 then r^5 else r^4)*c i :=by
  have sc:=(vol6.curryLeft v).map_smul_univ (fun j↦radialWeight r (i.succAbove j)) (i.removeNth B)
  rw [omit_weight r i,smul_eq_mul] at sc
  have d:=magnetic_basis B c i;rw [←expansion,o,mul_one] at d
  rw [show (fun j:Fin 5↦radialWeight r (i.succAbove j) • B (i.succAbove j))=
    (fun j↦radialWeight r (i.succAbove j) • i.removeNth B j) from rfl,sc,d];ring

theorem gradient_frame_F5 (e:TowerFrame)(o:(rows e).det=1)(f:D3Transverse→ℝ)(x:D3Transverse)
    (r:ℝ)(i:Fin 6):
    -(vol6.curryLeft (fun j↦gradient f x j)
      (fun j:Fin 5↦radialWeight r (i.succAbove j) • rows e (i.succAbove j)))=
      -((-1:ℝ)^i.val)*(if i=0 then r^5 else r^4)*fderiv ℝ f x (e i) :=by
  have h:=pullback_mag (rows e) (fun j↦gradient f x j) (fun a↦inner ℝ (e a) (gradient f x))
    (row_expansion e (gradient f x)) o r i
  rw [inner_gradient_right] at h; exact h

#print axioms gradient_frame_F5
end AdS5CFT4.Moduli.Multipoles.Mode
