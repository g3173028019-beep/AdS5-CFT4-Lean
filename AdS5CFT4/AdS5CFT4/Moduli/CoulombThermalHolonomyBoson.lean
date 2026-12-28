import AdS5CFT4.Moduli.CoulombThermalHolonomyModes
/-! The identical shifted Matsubara symbol for the original bosonic
and Faddeev–Popov operators in the flat diagonal holonomy.
The shift is derived from the literal finite matrix connection.
No periodic fermions are silently substituted at finite temperature. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombFermion.Holonomy
open Gauge Matrix Complex Finset LandauW CoulombBlock
open scoped BigOperators

def shifted{N:ℕ}(β:ℝ)(θ:Fin N→ℝ)(a b:Fin N)(p:Space→ℝ):Space→ℝ:=
    fun μ=>p μ-ScalarPhoton.eta μ*holRoot β θ a b μ

theorem actual_lower_shift{N:ℕ}(β:ℝ)(θ:Fin N→ℝ)(a b:Fin N)(p:Space→ℝ)(μ:Space):
    ScalarPhoton.lower (shifted β θ a b p) μ=ScalarPhoton.lower p μ-holRoot β θ a b μ:=by
  unfold ScalarPhoton.lower shifted ScalarPhoton.eta
  split_ifs <;>ring

theorem actual_hol_internal{N:ℕ}(β:ℝ)(θ:Fin N→ℝ)(x:Positions N)
    (I:ScalarLabel)(X:Colour N Smooth)(a b:Fin N):
    coupled continuum (smoothHol β θ x) (.inr I) X a b=
      const (-Complex.I*(displacement x a b I:ℂ))*X a b:=by
  rw [←actual_internal_root_entry x I X a b]
  simp [smoothHol,smoothVacuum,coupled_internal]

theorem actual_hol_wave_cov{N:ℕ}(β:ℝ)(θ:Fin N→ℝ)(x:Positions N)
    (p:Space→ℝ)(A:Colour N ℂ)(i:Label):
    coupled continuum (smoothHol β θ x) i (wave p A)=
      wave p (fun a b=>smoothRootCoeff (shifted β θ a b p) (displacement x a b) i*A a b):=by
  apply Matrix.ext;intro a b
  cases i with
  | inl μ=>
    rw [actual_temporal_shift]
    have J:continuum.partialD μ (ScalarPhoton.scalarMode p)=
        const (Complex.I*(ScalarPhoton.lower p μ:ℂ))*ScalarPhoton.scalarMode p:=
      ScalarPhoton.actual_mode_jet p μ
    simp only [wave,continuum.leibniz,const,d_constant,zero_mul,zero_add,J,
      smoothRootCoeff,Sum.elim_inl,actual_lower_shift,Complex.ofReal_sub,map_sub,map_mul,map_neg]
    ring
  | inr I=>
    rw [actual_hol_internal]
    simp only [wave,smoothRootCoeff,Sum.elim_inr,Complex.ofReal_neg,const,map_mul,map_neg]
    ring

theorem actual_hol_wave_box{N:ℕ}(β:ℝ)(θ:Fin N→ℝ)(x:Positions N)
    (p:Space→ℝ)(A:Colour N ℂ)(i:Label):
    actualBox continuum (smoothHol β θ x) i (wave p A)=
      wave p (fun a b=>(smoothRootCoeff (shifted β θ a b p) (displacement x a b) i)^2*A a b):=by
  unfold actualBox
  rw [actual_hol_wave_cov β θ x p A i,
    actual_hol_wave_cov β θ x p (fun a b=>smoothRootCoeff (shifted β θ a b p) (displacement x a b) i*A a b) i]
  congr 1
  ext a b;ring

theorem actual_hol_scalar_Eoperator{N:ℕ}(β:ℝ)(θ:Fin N→ℝ)(x:Positions N)
    (p:Space→ℝ)(A:Colour N ℂ)(a b:Fin N):
    (-(∑i:Label,actualBox continuum (smoothHol β θ x) i (wave p A))) a b=
      const (Eenergy (shifted β θ a b p) (displacement x a b):ℂ)*wave p A a b:=by
  simp only [actual_hol_wave_box,Matrix.neg_apply,Matrix.sum_apply,wave]
  unfold const
  simp only [map_mul,←Finset.sum_mul,←map_sum,root_coeff_square_sum,map_neg]
  ring

theorem actual_hol_ghost_symbol{N:ℕ}(β:ℝ)(θ:Fin N→ℝ)(x:Positions N)
    (p:Space→ℝ)(A:Colour N ℂ)(a b:Fin N):
    (- fixDiv continuum (smoothHol β θ x) (fun i=>coupled continuum (smoothHol β θ x) i (wave p A))) a b=
      const (Eenergy (shifted β θ a b p) (displacement x a b):ℂ)*wave p A a b:=by
  rw [ghost_operator]
  exact actual_hol_scalar_Eoperator β θ x p A a b

theorem actual_hol_vector_symbol{N:ℕ}(β:ℝ)(θ:Fin N→ℝ)(x:Positions N)
    (p:Space→ℝ)(A:Label→Colour N ℂ)(j:Label)(a b:Fin N):
    (- vectorEnd continuum (smoothHol β θ x) (fun i=>wave p (A i)) j) a b=
      const (Eenergy (shifted β θ a b p) (displacement x a b):ℂ)*wave p (A j) a b:=by
  unfold vectorEnd
  simp only [smoothHol_flat,Gauge.bracket,Matrix.zero_mul,Matrix.mul_zero,sub_self,smul_zero,sub_zero]
  exact actual_hol_scalar_Eoperator β θ x p (A j) a b

def matsubaraMom(β σ:ℝ)(n:ℤ)(k:Fin 3→ℝ):Space→ℝ:=
    Fin.cases (-(frequency β σ n)) k

theorem actual_Eenergy_matsubara{N:ℕ}(β σ:ℝ)(θ:Fin N→ℝ)(a b:Fin N)(n:ℤ)
    (k:Fin 3→ℝ)(d:ScalarLabel→ℝ):
    Eenergy (shifted β θ a b (matsubaraMom β σ n k)) d=
      (frequency β σ n-holRoot β θ a b 0)^2+(∑i,k i^2)+massSq d:=by
  unfold Eenergy
  rw [Fin.sum_univ_succ]
  congr 1
  have C:(shifted β θ a b (matsubaraMom β σ n k)) 0=
      -(frequency β σ n-holRoot β θ a b 0):=by
    simp [shifted,matsubaraMom,ScalarPhoton.eta];ring
  rw [C,neg_sq]
  have J(i:Fin 3):(shifted β θ a b (matsubaraMom β σ n k)) i.succ=k i:=by
    simp [shifted,matsubaraMom,ScalarPhoton.eta,holRoot,holCov,Fin.succ_ne_zero]
  simp_rw [J]

theorem actual_mode_periodicity(β σ:ℝ)(hb:β≠0)(n:ℤ)(k:Fin 3→ℝ)(y:Point):
    ev (y+β • direction 0) (ScalarPhoton.scalarMode (matsubaraMom β σ n k))=
      ev y (ScalarPhoton.scalarMode (matsubaraMom β σ n k))*
        Complex.exp (((2*Real.pi*σ:ℝ):ℂ)*Complex.I):=by
  change Complex.exp (ev (y+β • direction 0) (ScalarPhoton.modeLog _))=
    Complex.exp (ev y (ScalarPhoton.modeLog _))*_
  have G:ev (y+β • direction 0) (ScalarPhoton.modeLog (matsubaraMom β σ n k))=
      ev y (ScalarPhoton.modeLog (matsubaraMom β σ n k))+
        ((frequency β σ n*β:ℝ):ℂ)*Complex.I:=by
    unfold ScalarPhoton.modeLog
    simp only [map_sum,map_mul,ScalarPhoton.eval_const,ScalarPhoton.eval_coord,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,Complex.ofReal_add,mul_add,sum_add_distrib,direction]
    congr 1
    simp [Pi.single_apply,ScalarPhoton.lower,matsubaraMom,ScalarPhoton.eta,mul_assoc,←Finset.mul_sum]
    simp only [apply_ite Complex.ofReal,Complex.ofReal_zero,mul_ite,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,Fin.cases_zero,neg_neg]
    ring
  rw [G,Complex.exp_add]
  congr 1
  have E:frequency β σ n*β=(n:ℝ)*(2*Real.pi)+2*Real.pi*σ:=by unfold frequency;field_simp
  have F:((frequency β σ n*β:ℝ):ℂ)*Complex.I=
      (n:ℂ)*(2*(Real.pi:ℂ)*Complex.I)+(((2*Real.pi*σ:ℝ):ℂ)*Complex.I):=by rw [E];push_cast;ring
  rw [F,Complex.exp_add,Complex.exp_intCast_mul,Complex.exp_two_pi_mul_I,_root_.one_zpow,one_mul]

#print axioms actual_hol_wave_cov
#print axioms actual_hol_ghost_symbol
#print axioms actual_hol_vector_symbol
#print axioms actual_Eenergy_matsubara
#print axioms actual_mode_periodicity
end AdS5CFT4.Moduli.CoulombFermion.Holonomy
