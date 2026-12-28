import AdS5CFT4.SUSY.RadialTubeAngular
import AdS5CFT4.SUSY.RadialAngularCells
import AdS5CFT4.SUSY.RadialSpectralMoments
/-! Literal positive long-block angular measure at the previously measured
highR. The original descendant-support input B_{n,j}=0 for j>ℓ+n is
Hogervorst--Rychkov arXiv:1303.1111 (2.15),(3.2). Unitarity yields E>j+6
on actual nonzero cells. Hence the complex continuation is controlled on
Re t≥|Im θ| and every mixed jet in the strict interior. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialAngular
open Real Complex Filter Set PositiveCrossing RadialSpectralInverse
open scoped Topology Classical

def SpinSupport{ι:Type*}(d:ι→AngularDatum):Prop:=∀i n j,(d i).spin+n<j→(d i).B n j=0

def tubeEnergy{ι:Type*}(d:ι→AngularDatum)(p:AngularCell ι):ℝ:=cellEnergy (baseData d) p.1

def tubeReference{ι:Type*}(d:ι→AngularDatum)(p:AngularCell ι):ℝ:=angCell d highR p

lemma tube_ref_nonneg{ι:Type*}(d:ι→AngularDatum)(p:AngularCell ι):0≤tubeReference d p:=angCell_nonneg d high_pos.le p

lemma tube_support{ι:Type*}(d:ι→AngularDatum)(D:SpinSupport d)(p:AngularCell ι)
    (N:tubeReference d p≠0):(p.2:ℝ)+6<tubeEnergy d p:=by
  have J:p.2≤(d p.1.1).spin+p.1.2:=by
    by_contra! E
    apply N
    simp [tubeReference,angCell,D _ _ _ E]
  have T:(p.2:ℝ)≤((d p.1.1).spin:ℝ)+(p.1.2:ℝ):=by exact_mod_cast J
  unfold tubeEnergy cellEnergy baseData
  linarith [(d p.1.1).unitarity]

def tubeCell{ι:Type*}(d:ι→AngularDatum)(m n:ℕ)(t θ:ℂ)(p:AngularCell ι):ℂ:=
  (tubeReference d p:ℂ)*(-(tubeEnergy d p:ℂ))^m*
    Complex.exp (-(tubeEnergy d p:ℂ)*t)*angularJet p.2 n θ

def tubeJet{ι:Type*}(d:ι→AngularDatum)(m n:ℕ)(t θ:ℂ):ℂ:=∑'p,tubeCell d m n t θ p

lemma tube_energy_pos{ι:Type*}(d:ι→AngularDatum)(p:AngularCell ι):0<tubeEnergy d p:=
  lt_of_lt_of_le (by norm_num) (energy_ge_six (baseData d) p.1)

lemma scalar_tube_product_bound (j m n:ℕ)(w e a:ℝ)(W:0≤w)(E:0<e)(J:(j:ℝ)≤e)(θ:ℂ):
    w*e^m*Real.exp (-e*a)*‖angularJet j n θ‖≤
      w*e^(m+n)*Real.exp (-(a-|θ.im|)*e):=by
  have P:0≤w*e^m*Real.exp (-e*a):=mul_nonneg (mul_nonneg W (pow_nonneg E.le _)) (Real.exp_pos _).le
  have B:(j:ℝ)^n*Real.exp ((j:ℝ)*|θ.im|)≤e^n*Real.exp (e*|θ.im|):=
    mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) J _) (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right J (abs_nonneg _))) (Real.exp_pos _).le (pow_nonneg E.le _)
  calc
    _≤w*e^m*Real.exp (-e*a)*((j:ℝ)^n*Real.exp ((j:ℝ)*|θ.im|)):=
      mul_le_mul_of_nonneg_left (actual_angular_jet_bound j n θ) P
    _≤w*e^m*Real.exp (-e*a)*(e^n*Real.exp (e*|θ.im|)):=mul_le_mul_of_nonneg_left B P
    _=_:=by
      rw [pow_add]
      calc
        _=w*(e^m*e^n)*(Real.exp (-e*a)*Real.exp (e*|θ.im|)):=by ring
        _=_:=by rw [←Real.exp_add];congr 2;ring

theorem actual_tube_cell_bound{ι:Type*}(d:ι→AngularDatum)(D:SpinSupport d)
    (m n:ℕ)(t θ:ℂ)(p:AngularCell ι):
    ‖tubeCell d m n t θ p‖≤tubeReference d p*(tubeEnergy d p)^(m+n)*
      Real.exp (-(t.re-|θ.im|)*tubeEnergy d p):=by
  by_cases N:tubeReference d p=0
  · simp [tubeCell,N]
  have E:=tube_energy_pos d p
  have J:(p.2:ℝ)≤tubeEnergy d p:=by linarith [tube_support d D p N]
  unfold tubeCell
  simp only [norm_mul,Complex.norm_real,norm_pow,norm_neg,Real.norm_eq_abs,
    abs_of_nonneg (tube_ref_nonneg d p),abs_of_pos E,Complex.norm_exp]
  have Re:(-(tubeEnergy d p:ℂ)*t).re= -tubeEnergy d p*t.re:=by simp [Complex.neg_re,Complex.mul_re]
  rw [Re]
  exact scalar_tube_product_bound p.2 m n (tubeReference d p) (tubeEnergy d p) t.re (tube_ref_nonneg d p) E J θ

lemma tube_reference_summable{ι:Type*}(d:ι→AngularDatum){c:ℝ}(hc:3/4<c)
    (cross:HasSum (fun i=>weight (baseData d i)*kernel (baseData d i).gLow (baseData d i).gHigh) (S2 c)):
    Summable (tubeReference d):=(actual_angular_cell_sum d high_pos.le (actual_reference_cells (baseData d) hc cross).1).1

theorem actual_tube_base_summable{ι:Type*}(d:ι→AngularDatum)(D:SpinSupport d)
    (R:Summable (tubeReference d))(t θ:ℂ)(H:|θ.im|≤t.re):
    Summable (fun p=>‖tubeCell d 0 0 t θ p‖):=by
  apply R.of_nonneg_of_le (fun _=>norm_nonneg _)
  intro p
  have E:=actual_tube_cell_bound d D 0 0 t θ p
  simp only [Nat.zero_add,pow_zero,mul_one] at E
  exact E.trans (mul_le_of_le_one_right (tube_ref_nonneg d p) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (tube_energy_pos d p).le)))

theorem actual_tube_jet_major{ι:Type*}(d:ι→AngularDatum)(D:SpinSupport d)(m n:ℕ)
    (t θ:ℂ)(a:ℝ)(A:0<a)(H:a≤t.re-|θ.im|)(p:AngularCell ι):
    ‖tubeCell d m n t θ p‖≤tubeReference d p*momentBound (m+n) a:=by
  apply (actual_tube_cell_bound d D m n t θ p).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (energy_moment_bound (m+n) A H (tube_energy_pos d p).le) (tube_ref_nonneg d p)

theorem actual_tube_jet_summable{ι:Type*}(d:ι→AngularDatum)(D:SpinSupport d)(R:Summable (tubeReference d))
    (m n:ℕ)(t θ:ℂ)(H:|θ.im|<t.re):Summable (fun p=>‖tubeCell d m n t θ p‖):=
  (R.mul_right _).of_nonneg_of_le (fun p=>norm_nonneg _)
    (actual_tube_jet_major d D m n t θ (t.re-|θ.im|) (by linarith) le_rfl)

theorem actual_tube_jet_norm{ι:Type*}(d:ι→AngularDatum)(D:SpinSupport d)(R:Summable (tubeReference d))
    (m n:ℕ)(t θ:ℂ)(H:|θ.im|<t.re):
    ‖tubeJet d m n t θ‖≤(∑'p,tubeReference d p)*momentBound (m+n) (t.re-|θ.im|):=by
  have E:=actual_tube_jet_summable d D R m n t θ H
  unfold tubeJet
  calc
    _≤∑'p,‖tubeCell d m n t θ p‖:=norm_tsum_le_tsum_norm E
    _≤∑'p,tubeReference d p*momentBound (m+n) (t.re-|θ.im|):=
      E.tsum_le_tsum (actual_tube_jet_major d D m n t θ _ (by linarith) le_rfl) (R.mul_right _)
    _=_:=tsum_mul_right

#print axioms tube_support
#print axioms actual_tube_cell_bound
#print axioms actual_tube_base_summable
#print axioms actual_tube_jet_norm
end AdS5CFT4.SUSY.RadialAngular
