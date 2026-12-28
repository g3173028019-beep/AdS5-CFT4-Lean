import AdS5CFT4.Gauge.BulkSoundCauchyMatrix

/-! # Interior regularity of the noncharacteristic metric reconstruction
A once differentiable master derivative produces an actual second derivative
of all four metric amplitudes. Smoothness is checked from the determinant and
cofactors; the radial Einstein evolution is not postulated as regularity. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.Raw
open Complex Matrix

private theorem dvec4 {Y :Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a b c d:ℝ→Y} {r:ℝ} (A:DifferentiableAt ℝ a r) (B:DifferentiableAt ℝ b r)
    (C:DifferentiableAt ℝ c r) (D:DifferentiableAt ℝ d r) :
    DifferentiableAt ℝ (fun t=>![a t,b t,c t,d t]) r := by
  apply differentiableAt_pi.mpr;intro i;fin_cases i
  · exact A
  · exact B
  · exact C
  · exact D
private theorem dK {r:ℝ} {w q:ℂ} (fnz:f r≠0) : DifferentiableAt ℝ (fun t:ℝ=>system0 w q t) r ∧
    DifferentiableAt ℝ (fun t:ℝ=>cSource w q t) r:=by
  have U:DifferentiableAt ℝ (fun t:ℝ=>(t:ℂ)) r:=(hasDerivAt_id' r).ofReal_comp.differentiableAt
  have F:DifferentiableAt ℝ (fun t:ℝ=>f t) r:=(differentiableAt_const (1:ℂ)).sub (U.pow 2)
  have FI:=F.inv fnz
  have F2I: DifferentiableAt ℝ (fun t:ℝ=>(2*f (t:ℂ))⁻¹) r:=((differentiableAt_const (2:ℂ)).mul F).inv (mul_ne_zero (by norm_num:(2:ℂ)≠0) fnz)
  constructor <;> simp only [system0,cSource] <;> apply dvec4 <;> apply dvec4
  all_goals first | exact differentiableAt_const _ | (simp only [div_eq_mul_inv];fun_prop) | fun_prop

private theorem det_der {n:ℕ} {A:ℝ→Matrix (Fin n) (Fin n) ℂ} {r:ℝ}
    (h:∀i j,DifferentiableAt ℝ (fun u=>A u i j) r) : DifferentiableAt ℝ (fun u=>(A u).det) r:=by
  simp_rw [Matrix.det_apply'];fun_prop (disch:=intros;apply h)

private theorem inverse_entry {A:ℝ→Matrix (Fin 4) (Fin 4) ℂ} {r:ℝ}
    (h:∀i j,DifferentiableAt ℝ (fun u=>A u i j) r) (d:(A r).det≠0) (i j:Fin 4):
    DifferentiableAt ℝ (fun u=>(A u)⁻¹ i j) r:=by
  simp_rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_fin_succ_eq_det_submatrix]
  apply ((det_der h).inv d).mul
  apply DifferentiableAt.const_mul
  apply det_der;intro k m;exact h _ _

private theorem d_inv {A:ℝ→Matrix (Fin 4) (Fin 4) ℂ} {r:ℝ} (h:DifferentiableAt ℝ A r) (d:(A r).det≠0) :
    DifferentiableAt ℝ (fun u=>(A u)⁻¹) r:=by
  apply differentiableAt_pi.mpr;intro i;
  apply differentiableAt_pi.mpr;intro j
  exact inverse_entry (A:=A) (fun i j=>differentiableAt_pi.mp (differentiableAt_pi.mp h i) j) d i j

private theorem d_mat_vec {A B:ℝ→Matrix (Fin 4) (Fin 4) ℂ} {S:ℝ→V4} {z:ℝ→ℂ} {r:ℝ}
    (da:DifferentiableAt ℝ A r) (db:DifferentiableAt ℝ B r) (ds:DifferentiableAt ℝ S r)
    (dz:DifferentiableAt ℝ z r) :
    DifferentiableAt ℝ (fun t=>(A t*B t)*ᵥ S t+(A t)*ᵥ ![0,0,0,z t]) r := by
  have a (i j:Fin 4):DifferentiableAt ℝ (fun t=>A t i j) r:=differentiableAt_pi.mp (differentiableAt_pi.mp da i) j
  have b (i j:Fin 4):DifferentiableAt ℝ (fun t=>B t i j) r:=differentiableAt_pi.mp (differentiableAt_pi.mp db i) j
  have s (i:Fin 4):DifferentiableAt ℝ (fun t=>S t i) r:=differentiableAt_pi.mp ds i
  have vz:DifferentiableAt ℝ (fun t=>(![0,0,0,z t]:V4)) r:=dvec4 (differentiableAt_const _) (differentiableAt_const _) (differentiableAt_const _) dz
  have zz (i:Fin 4):DifferentiableAt ℝ (fun t=>(![0,0,0,z t]:V4) i) r:=differentiableAt_pi.mp vz i
  apply differentiableAt_pi.mpr;intro i
  simp only [Pi.add_apply,mulVec,dotProduct,Matrix.mul_apply]
  fun_prop (disch:=intros;first | apply a | apply b | apply s | apply zz)

theorem slope_regular {w q:ℂ} {r:ℝ} {S:ℝ→V4} {z:ℝ→ℂ}
    (fnz:f r≠0) (D:q^2*((r:ℂ)^2-3)+3*w^2≠0)
    (ds:DifferentiableAt ℝ S r) (dz:DifferentiableAt ℝ z r) :
    DifferentiableAt ℝ (fun t:ℝ=>slope4 w q t (z t) (S t)) r := by
  obtain ⟨K,C⟩:=dK (w:=w) (q:=q) fnz
  have n:(system0 w q r).det≠0 := by rw [det0 fnz];exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ D)) (by norm_num)
  exact d_mat_vec (A:=fun t:ℝ=>(system0 w q t)⁻¹) (B:=fun t:ℝ=>cSource w q t) (d_inv K n) C ds dz
#print axioms slope_regular
end AdS5CFT4.Gauge.BulkSound.Raw
