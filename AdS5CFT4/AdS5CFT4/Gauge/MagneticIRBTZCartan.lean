import AdS5CFT4.Gauge.MagneticIRBTZStatic

/-! Original STU Cartesian Cartan electric modes. A background field
in each of the three SO(2) planes is B_c=B_canonical/√3. Its equal
sum is the previously verified magnetic BTZ branch. Pure external
electric perturbations do not generate a linear metric/scalar source:
their original F_ext g^-1 F_mag^T cross-contraction vanishes. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticIR
open Matrix Real
open AdS5CFT4.Gauge.MagneticBTZ (transverse longitudinal ecc classified f)

def stressCross (ell H W r a b e B:ℝ) : Matrix I I ℝ :=
  fullField a b e 0 * inv5 ell H W r * (fullField 0 0 0 B).transpose

theorem cross_stress (ell H W r a b e B:ℝ) : stressCross ell H W r a b e B=0 := by
  rw [stressCross,fullField,fullField,inverse_blocks,Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply]
  have E:extField 0 0 0=0:=by ext i j;fin_cases i <;>fin_cases j <;>norm_num [extField]
  have M:magField 0=0:=by ext i j;fin_cases i <;>fin_cases j <;>norm_num [magField]
  simp [E,M]

theorem cross_stress_reverse (ell H W r a b e B:ℝ) :
    fullField 0 0 0 B * inv5 ell H W r * (fullField a b e 0).transpose = 0 := by
  rw [fullField,fullField,inverse_blocks,Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply]
  have E:extField 0 0 0=0:=by ext i j;fin_cases i <;>fin_cases j <;>norm_num [extField]
  have M:magField 0=0:=by ext i j;fin_cases i <;>fin_cases j <;>norm_num [magField]
  simp [E,M]

abbrev Three:=Fin 3→ℝ

/-- Actual six-term kernel from wedge_original, on the selected
equal-background STU branch. -/
def mix (B W:ℝ) (x:Three) : Three := fun i=>(B/W)*((∑j:Fin 3,x j)-x i)

def singlet (x:Three) : ℝ := (∑j:Fin 3,x j)/3

theorem mix_eigen_singlet (B W q:ℝ) (i:Fin 3) :
    mix B W (fun _=>q) i=(2*B/W)*q := by
  simp [mix,Fin.sum_univ_three]
  ring

theorem mix_eigen_plane (B W:ℝ) (x:Three) (h:∑j,x j=0) (i:Fin 3) :
    mix B W x i=-(B/W)*x i := by simp [mix,h]

theorem actual_three_decompose (x:Three) :
    (fun i=>singlet x+(x i-singlet x))=x ∧ (∑i:Fin 3,(x i-singlet x))=0 := by
  constructor
  · ext i;ring
  · simp [singlet,Fin.sum_univ_three]
    ring

theorem actual_curvature_branch {L ell H W r B:ℝ} (hl:0<L) (he:0<ell)
    (hw:0<W) (hr:0<r) (hb:0<B) (eq:ecc L ell H W r B) :
    ell=L/sqrt 3 ∧ (B/sqrt 3)/W=2/L := by
  obtain ⟨s,t⟩:=(classified hl he hw hr).mp eq
  refine ⟨s,?_⟩
  rw [t,transverse,abs_of_pos hb]
  field_simp

theorem actual_dimensionless_masses {L ell H W r B:ℝ} (hl:0<L) (he:0<ell)
    (hw:0<W) (hr:0<r) (hb:0<B) (eq:ecc L ell H W r B) :
    (2*(B/sqrt 3)/W)*ell=4/sqrt 3 ∧
    (-(B/sqrt 3)/W)*ell= -2/sqrt 3 := by
  have o:=actual_curvature_branch hl he hw hr hb eq
  have m:2*(B/sqrt 3)/W=2*((B/sqrt 3)/W):=by ring
  have n:-(B/sqrt 3)/W=-((B/sqrt 3)/W):=by ring
  rw [m,n,o.1,o.2]
  constructor <;> field_simp <;>ring

/-- Same original wedge row, now for *both* other Cartans.
No identification of current magnitude from an assumed IR mass. -/
theorem other_two_wedge (a b e A C E B:ℝ) (i j:Fin 3) :
    wedgeRow (fullField a b e B) (fullField A C E B) i j=
    wedgeRow (fullField (a+A) (b+C) (e+E) B) (fullField 0 0 0 B) i j:=by
  rw [wedge_original,wedge_original]
  fin_cases i <;>fin_cases j <;>norm_num [extField] <;>ring

theorem actual_polarization {ell W r u v mu:ℝ} (he:0<ell) (hw:0<W) (hr:0<r)
    (H B:ℝ) {a b:ℝ→ℝ} (du:HasDerivAt (radialU ell a) u r)
    (dv:HasDerivAt (radialV ell H b) v r)
    (x:Three) (eigen:∀i,mix B W x i=mu*x i) (nonzero:∃ i,x i≠0) :
    (∀ i:Fin 3,originalSelected ell H W B (fun t=>x i*a t) (fun t=>x i*b t) r
       (((∑j,x j)-x i)*a r) (((∑j,x j)-x i)*b r)) ↔
    v=-mu*a r ∧ u=-mu*b r := by
  have U (i:Fin 3) : HasDerivAt (radialU ell (fun t=>x i*a t)) (x i*u) r:=by
    convert du.const_mul (x i) using 1
    funext t;unfold radialU;ring
  have V (i:Fin 3) : HasDerivAt (radialV ell H (fun t=>x i*b t)) (x i*v) r:=by
    convert dv.const_mul (x i) using 1
    funext t;unfold radialV;ring
  have E (i:Fin 3) :
      originalSelected ell H W B (fun t=>x i*a t) (fun t=>x i*b t) r
       (((∑j,x j)-x i)*a r) (((∑j,x j)-x i)*b r) ↔
      x i*v= x i*(-mu*a r) ∧ x i*u=x i*(-mu*b r):=by
    rw [original_equations he hw hr H B (U i) (V i)]
    have m:=eigen i
    unfold mix at m
    rw [show -(B/W)*(((∑j,x j)-x i)*a r)= -((B/W)*((∑j,x j)-x i))*a r by ring,
        show -(B/W)*(((∑j,x j)-x i)*b r)= -((B/W)*((∑j,x j)-x i))*b r by ring,m]
    constructor <;> rintro ⟨a0,b0⟩ <;> constructor <;> linarith
  simp_rw [E]
  constructor
  · intro h
    obtain ⟨i,hi⟩:=nonzero
    exact ⟨mul_left_cancel₀ hi (h i).1,mul_left_cancel₀ hi (h i).2⟩
  · rintro ⟨a0,b0⟩ i
    simp [a0,b0]

#print axioms cross_stress
#print axioms actual_three_decompose
#print axioms actual_dimensionless_masses
#print axioms other_two_wedge
#print axioms actual_polarization
end AdS5CFT4.Gauge.MagneticIR
