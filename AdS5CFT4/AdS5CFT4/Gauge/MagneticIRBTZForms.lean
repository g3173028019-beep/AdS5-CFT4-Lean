import AdS5CFT4.Gauge.MagneticEinstein

/-! Finite-temperature magnetic throat, true external Cartan electric
perturbation. Coordinates (v,r,z,x,y), orientation dv∧dr∧dz∧dx∧dy.
The old zero-temperature compact H² vector problem is not used.
The external metric is regular ingoing BTZ, transverse magnetic plane
has constant scale W.  This leaf computes the actual raised 2-form. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticIR
open Matrix Real
open AdS5CFT4.Gauge.MagneticBTZ

def metric3 (ell H r:ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (g ell H r)
def inv3 (ell H r:ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (gi ell H r)

theorem metric_rows (ell H r:ℝ) :
    metric3 ell H r = !![-f ell H r,1,0; 1,0,0; 0,0,r^2/ell^2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [metric3,g,chart,AdS5CFT4.Moduli.Black.metric]

theorem inverse_rows (ell H r:ℝ) :
    inv3 ell H r = !![0,1,0; 1,f ell H r,0; 0,0,ell^2/r^2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [inv3,gi,chart,AdS5CFT4.Moduli.Black.inverse]

def metric5 (ell H W r:ℝ) : Matrix (Fin 3⊕Fin 2) (Fin 3⊕Fin 2) ℝ :=
  Matrix.of (met ell H W r)

def inv5 (ell H W r:ℝ) : Matrix (Fin 3⊕Fin 2) (Fin 3⊕Fin 2) ℝ :=
  Matrix.of (inv ell H W r)

theorem metric_blocks (ell H W r:ℝ) : metric5 ell H W r =
    Matrix.fromBlocks (metric3 ell H r) 0 0 (W • (1:Matrix (Fin 2) (Fin 2) ℝ)) := by
  ext i j
  cases i <;> cases j <;> simp [metric5,metric3,met,Matrix.fromBlocks,Matrix.one_apply,Matrix.smul_apply]

theorem inverse_blocks (ell H W r:ℝ) : inv5 ell H W r =
    Matrix.fromBlocks (inv3 ell H r) 0 0 ((1/W) • (1:Matrix (Fin 2) (Fin 2) ℝ)) := by
  ext i j
  cases i <;> cases j <;> simp [inv5,inv3,MagneticBTZ.inv,Matrix.fromBlocks,Matrix.one_apply,Matrix.smul_apply]

theorem actual_volume {ell r W:ℝ} (he:0<ell) (hr:0<r) (hw:0<W) (H:ℝ) :
    sqrt (-(metric5 ell H W r).det)=r*W/ell := by
  rw [metric_blocks,Matrix.det_fromBlocks_zero₂₁,metric_rows,Matrix.det_fin_three,
      Matrix.det_smul,Fintype.card_fin,Matrix.det_one,mul_one]
  simp
  rw [show r^2/ell^2*W^2=(r*W/ell)^2 by ring, sqrt_sq (by positivity)]

def extField (a b e:ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0,-a,e;a,0,b;-e,-b,0]

def magField (B:ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0,B;-B,0]

def fullField (a b e B:ℝ) : Matrix (Fin 3⊕Fin 2) (Fin 3⊕Fin 2) ℝ :=
  Matrix.fromBlocks (extField a b e) 0 0 (magField B)

def raised3 (ell H r a b e:ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  inv3 ell H r * extField a b e * (inv3 ell H r).transpose

theorem raised_rows (ell H r a b e:ℝ) :
    raised3 ell H r a b e =
       !![0,a,b*ell^2/r^2; -a,0,(e+f ell H r*b)*ell^2/r^2;
          -b*ell^2/r^2,-(e+f ell H r*b)*ell^2/r^2,0] := by
  rw [raised3,inverse_rows]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_three,extField] <;>ring

def raised5 (ell H W r a b e B:ℝ) : Matrix (Fin 3⊕Fin 2) (Fin 3⊕Fin 2) ℝ :=
  inv5 ell H W r * fullField a b e B * (inv5 ell H W r).transpose

theorem raised_blocks (ell H W r a b e B:ℝ) :
    raised5 ell H W r a b e B =
      Matrix.fromBlocks (raised3 ell H r a b e) 0 0 ((1/W^2) • magField B) := by
  rw [raised5,inverse_blocks,fullField,Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
  simp [raised3,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  congr 1
  ring

/-- Hodge complement components of the actual 5D raised field.
For this support all others vanish; orientation fixed as above. -/
def starExternal (ell H W r a b e B:ℝ) (i:Fin 3) : ℝ :=
  sqrt (-(metric5 ell H W r).det) *
    (if i=0 then raised5 ell H W r a b e B (.inl 1) (.inl 2)
     else if i=1 then -raised5 ell H W r a b e B (.inl 0) (.inl 2)
     else raised5 ell H W r a b e B (.inl 0) (.inl 1))

theorem hodge_external {ell r W:ℝ} (he:0<ell) (hr:0<r) (hw:0<W)
    (H a b e B:ℝ) :
    (fun i=>starExternal ell H W r a b e B i) =
      ![W*ell/r*(e+f ell H r*b),-W*ell/r*b,W*r/ell*a] := by
  funext i
  rw [starExternal, actual_volume he hr hw,raised_blocks,raised_rows]
  fin_cases i <;> norm_num <;> field_simp <;>ring_nf <;> simp

def starMagnetic (ell H W r a b e B:ℝ) : ℝ :=
  sqrt (-(metric5 ell H W r).det) * raised5 ell H W r a b e B (.inr 0) (.inr 1)

theorem hodge_magnetic {ell r W:ℝ} (he:0<ell) (hr:0<r) (hw:0<W)
    (H a b e B:ℝ) : starMagnetic ell H W r a b e B=r*B/(ell*W) := by
  rw [starMagnetic,actual_volume he hr hw,raised_blocks]
  norm_num [magField]
  field_simp

#print axioms actual_volume
#print axioms raised_blocks
#print axioms hodge_external
#print axioms hodge_magnetic
end AdS5CFT4.Gauge.MagneticIR
