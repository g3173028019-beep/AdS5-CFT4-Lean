import AdS5CFT4.Moduli.CoulombInstantonScalar
/-! Actual singular-gauge BPST curvature on the punctured real
four-space, independently from the previously checked regular
gauge. The selected background is genuinely self-dual. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombInstanton
open AdS5CFT4.Localization.BPSTConnection
open AdS4CFT3.OneLoop.Frame (eps)
open Real Finset
open scoped BigOperators

def coeffSlope(ρ:ℝ)(x:X):ℝ:= -2*ρ^2*(2*n2 x+ρ^2)/((n2 x)^2*(D ρ x)^2)

theorem coeff_jet {ρ:ℝ}(rp:0<ρ)(x:X)(xp:0<n2 x)(i:Fin 4):
    HasDerivAt (fun t=>coeff ρ (shift x i t)) (2*x i*coeffSlope ρ x) 0:=by
  have dp:=dpos rp x
  have J(s:ℝ):HasDerivAt (fun t:ℝ=>s+2*x i*t+t^2) (2*x i) 0:=by
    convert ((((hasDerivAt_id' (0:ℝ)).const_mul (2*x i)).const_add s).fun_add
      ((hasDerivAt_id' (0:ℝ)).pow 2)) using 1
    norm_num
  unfold coeff coeffSlope
  simp_rw [shift_n2,shift_D]
  have H:=((hasDerivAt_const (0:ℝ) (2*ρ^2)).fun_div
    ((J (n2 x)).fun_mul (J (D ρ x))) (by simpa using mul_ne_zero xp.ne' dp.ne'))
  apply H.congr_deriv
  norm_num
  field_simp [xp.ne',dp.ne']
  unfold D
  ring

theorem actual_singular_partial {ρ:ℝ}(rp:0<ρ)(x:X)(xp:0<n2 x)(a:Fin 3)(i k:Fin 4):
    coordD k (fun y=>singularA ρ y a i) x=
      2*x k*coeffSlope ρ x*barLine a i x+coeff ρ x*barEta a i k:=by
  unfold coordD
  have J:HasDerivAt (fun t=>barLine a i (shift x k t)) (barEta a i k) 0:=by
    simp_rw [shift_barLine]
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (barEta a i k)).const_add (barLine a i x))
  apply ((coeff_jet rp x xp k).fun_mul J).deriv.trans
  simp [shift,barLine,coeff,n2,D]

def singularF(ρ:ℝ)(x:X)(a:Fin 3)(i j:Fin 4):ℝ:=
    coordD i (fun y=>singularA ρ y a j) x-coordD j (fun y=>singularA ρ y a i) x+
      cross (fun b=>singularA ρ x b i) (fun c=>singularA ρ x c j) a

def radialAnti(x:X)(a:Fin 3)(i j:Fin 4):ℝ:=x i*barLine a j x-x j*barLine a i x

theorem actual_curvature_general {ρ:ℝ}(rp:0<ρ)(x:X)(xp:0<n2 x)(a:Fin 3)(i j:Fin 4):
    singularF ρ x a i j=
      ((n2 x)*(coeff ρ x)^2-2*coeff ρ x)*barEta a i j+
        (2*coeffSlope ρ x+(coeff ρ x)^2)*radialAnti x a i j:=by
  unfold singularF radialAnti
  rw [actual_singular_partial rp x xp,actual_singular_partial rp x xp,barSkew a j i]
  unfold singularA
  change _+cross (fun b=>coeff ρ x*lines x i b) (fun c=>coeff ρ x*lines x j c) a=_
  rw [cross_smul,actual_bracket_lines]
  ring

theorem actual_coeffs {ρ:ℝ}(rp:0<ρ)(x:X)(xp:0<n2 x):
    n2 x*(coeff ρ x)^2-2*coeff ρ x= -4*ρ^2/(D ρ x)^2 ∧
    2*coeffSlope ρ x+(coeff ρ x)^2= -8*ρ^2/(n2 x*(D ρ x)^2):=by
  have dp:=dpos rp x
  constructor <;>simp only [coeff,coeffSlope] <;>field_simp [xp.ne',dp.ne'] <;>(try unfold D) <;>ring

theorem actual_singular_curvature {ρ:ℝ}(rp:0<ρ)(x:X)(xp:0<n2 x)(a:Fin 3)(i j:Fin 4):
    singularF ρ x a i j=(-4*ρ^2/(D ρ x)^2)*(barEta a i j+2/n2 x*radialAnti x a i j):=by
  rw [actual_curvature_general rp x xp]
  obtain ⟨h1,h2⟩:=actual_coeffs rp x xp
  rw [h1,h2]
  ring

theorem actual_selfdual_numerators(x:X)(a:Fin 3):
    n2 x*(barEta a 0 1-barEta a 2 3)+2*(radialAnti x a 0 1-radialAnti x a 2 3)=0 ∧
    n2 x*(barEta a 0 2-barEta a 3 1)+2*(radialAnti x a 0 2-radialAnti x a 3 1)=0 ∧
    n2 x*(barEta a 0 3-barEta a 1 2)+2*(radialAnti x a 0 3-radialAnti x a 1 2)=0:=by
  fin_cases a <;>refine ⟨?_,?_,?_⟩ <;>
    norm_num [radialAnti,barLine,barEta,eta,eps,Fin.ofNat,n2,Fin.sum_univ_four] <;>ring

theorem actual_singular_selfdual {ρ:ℝ}(rp:0<ρ)(x:X)(xp:0<n2 x)(a:Fin 3):
    singularF ρ x a 0 1=singularF ρ x a 2 3 ∧
    singularF ρ x a 0 2=singularF ρ x a 3 1 ∧
    singularF ρ x a 0 3=singularF ρ x a 1 2:=by
  obtain ⟨h1,h2,h3⟩:=actual_selfdual_numerators x a
  simp_rw [actual_singular_curvature rp x xp]
  constructor
  · congr 1
    field_simp [xp.ne']
    linarith
  · constructor
    · congr 1
      field_simp [xp.ne']
      linarith
    · congr 1
      field_simp [xp.ne']
      linarith

#print axioms actual_singular_partial
#print axioms actual_singular_curvature
#print axioms actual_singular_selfdual
end AdS5CFT4.Moduli.CoulombInstanton
