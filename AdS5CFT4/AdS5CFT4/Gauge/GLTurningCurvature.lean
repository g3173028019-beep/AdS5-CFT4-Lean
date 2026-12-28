import AdS5CFT4.Gauge.GLTurningTensor
/-! Mixed-index curvature rotation R^i_b j b/g_bb of a diagonal
spherical tensor. Use exact Levi-Civita symmetries for opposite
sectional orientations; compute original off-diagonal rows from
their nonholonomic connection. -/
noncomputable section
namespace AdS5CFT4.Gauge.GLTurningTT
open Real Filter Set
open AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Black.Ix AdS5CFT4.Moduli.Global
open scoped Topology

def curvatureRaw(f:ℝ→ℝ)(u:ℝ)(i j b:Ix):ℝ:=
  ((if j=r then deriv (fun z=>staticGamma f z i b b) u else 0)-
    (if b=r then deriv (fun z=>staticGamma f z i j b) u else 0)+
    sum5 (fun p=>staticGamma f u i j p*staticGamma f u p b b-
      staticGamma f u i b p*staticGamma f u p j b-
      bracketCoeff p j b*staticGamma f u i p b))/eDiag f u b

theorem true_diagonal_section(f:ℝ→ℝ)(u:ℝ)(i b:Ix):
    curvatureRaw f u i i b=GLTT.sectionRaw f u i b:=rfl

theorem diagonal_antisymmetric(f:ℝ→ℝ)(u:ℝ)(i:Ix):curvatureRaw f u i i i=0:=by
  unfold curvatureRaw
  simp [bracketCoeff,angular,AdS4CFT3.OneLoop.Frame.eps]
  cases i <;>simp [bracketCoeff,angular,AdS4CFT3.OneLoop.Frame.eps,sum5]
  rename_i j
  fin_cases j <;>norm_num [Fin.sum_univ_three]

theorem reversed_vr {f d:ℝ→ℝ}{u dd:ℝ}(up:0<u)(fp:0<f u)
    (F:∀z>0,HasDerivAt f (d z) z)(D:HasDerivAt d dd u):
    curvatureRaw f u r r v= -dd/2:=by
  unfold curvatureRaw
  rw [show (if r=r then deriv (fun z=>staticGamma f z r v v) u else 0)=
    rPiece u (f u) (d u) dd v by simpa using d_radial_piece up fp F D v]
  simp only [euclidean_symbols up (F u up) fp]
  norm_num [rPiece,staticSym,eDiag,sum5,Fin.sum_univ_three,bracketCoeff,angular]
  field_simp [up.ne',fp.ne'];ring

theorem reversed_ra {f d:ℝ→ℝ}{u:ℝ}(up:0<u)(fp:0<f u)
    (F:∀z>0,HasDerivAt f (d z) z)(i:Fin 3):
    curvatureRaw f u (x i) (x i) r= -(d u)/(2*u):=by
  have ev:(fun z=>staticGamma f z (x i) (x i) r)=ᶠ[𝓝 u](fun z=>1/z):=by
    filter_upwards [eventually_gt_nhds up,(F u up).continuousAt (Ioi_mem_nhds fp)] with z zp zf
    simp [euclidean_symbols zp (F z zp) zf,staticSym]
  have J:deriv (fun z=>staticGamma f z (x i) (x i) r) u= -1/u^2:=by
    rw [ev.deriv_eq]
    change deriv ((fun z:ℝ=>1)/(fun z:ℝ=>z)) u= -1/u^2
    simpa only [zero_mul,one_mul,zero_sub] using ((hasDerivAt_const u (1:ℝ)).div (hasDerivAt_id' u) up.ne').deriv
  unfold curvatureRaw
  simp only [euclidean_symbols up (F u up) fp,show x i≠r from by simp,ite_false,ite_true,J]
  fin_cases i <;>norm_num [staticSym,eDiag,sum5,Fin.sum_univ_three,bracketCoeff,angular,
    AdS4CFT3.OneLoop.Frame.eps] <;>field_simp [up.ne',fp.ne'] <;>ring

theorem reversed_va {f:ℝ→ℝ}{u d:ℝ}(up:0<u)(fp:0<f u)(F:HasDerivAt f d u)(i:Fin 3):
    curvatureRaw f u (x i) (x i) v= -d/(2*u):=by
  unfold curvatureRaw
  simp only [euclidean_symbols up F fp]
  fin_cases i <;>norm_num [staticSym,eDiag,sum5,Fin.sum_univ_three,bracketCoeff,angular] <;>
    field_simp [up.ne',fp.ne'] <;>ring

theorem off_diag_zero {f d:ℝ→ℝ}{u:ℝ}(up:0<u)(fp:0<f u)(F:∀z>0,HasDerivAt f (d z) z)
    (i j b:Ix)(ij:i≠j):curvatureRaw f u i j b=0:=by
  have E:∀b:Ix,(if j=r then deriv (fun z=>staticGamma f z i b b) u else 0)=0:=by
    intro b;split_ifs with h
    · subst j
      have ev:(fun z=>staticGamma f z i b b)=ᶠ[𝓝 u](fun _=>0):=by
        filter_upwards [eventually_gt_nhds up,(F u up).continuousAt (Ioi_mem_nhds fp)] with z zp zf
        rw [euclidean_symbols zp (F z zp) zf]
        cases i <;>cases b <;>simp_all [staticSym,AdS4CFT3.OneLoop.Frame.eps]
      rw [ev.deriv_eq];simp
    · rfl
  have J:(if b=r then deriv (fun z=>staticGamma f z i j b) u else 0)=0:=by
    split_ifs with h
    · subst b
      have ev:(fun z=>staticGamma f z i j r)=ᶠ[𝓝 u](fun _=>0):=by
        filter_upwards [eventually_gt_nhds up,(F u up).continuousAt (Ioi_mem_nhds fp)] with z zp zf
        rw [euclidean_symbols zp (F z zp) zf]
        cases i <;>cases j <;>simp_all [staticSym]
      rw [ev.deriv_eq];simp
    · rfl
  unfold curvatureRaw
  rw [E,J]
  simp only [euclidean_symbols up (F u up) fp]
  rcases i with (_|_|i) <;>rcases j with (_|_|j) <;>rcases b with (_|_|b) <;>simp_all [staticSym,eDiag,sum5,Fin.sum_univ_three,
    bracketCoeff,angular,AdS4CFT3.OneLoop.Frame.eps]
  all_goals try fin_cases i
  all_goals try fin_cases j
  all_goals try fin_cases b
  all_goals norm_num [staticSym,eDiag,sum5,Fin.sum_univ_three,bracketCoeff,angular,
    AdS4CFT3.OneLoop.Frame.eps] at *
  all_goals try contradiction
  all_goals try field_simp [up.ne',fp.ne']
  all_goals ring

def curvature(f T Q A:ℝ→ℝ)(u:ℝ)(i j:Ix):ℝ:=
  sum5 (fun b=>curvatureRaw f u i j b*eig (T u) (Q u) (A u) b)
def curvExpected(u f d dd t q a:ℝ):Ix→ℝ
  | v=> -dd*q/2-3*d*a/(2*u)
  | r=> -dd*t/2-3*d*a/(2*u)
  | x _=> -d*(t+q)/(2*u)+2*(1-f)*a/u^2

theorem actual_curvature_all {f d T Q A:ℝ→ℝ}{u dd:ℝ}(up:0<u)(fp:0<f u)
    (F:∀z>0,HasDerivAt f (d z) z)(D:HasDerivAt d dd u)(i j:Ix):
    curvature f T Q A u i j=if i=j then curvExpected u (f u) (d u) dd (T u) (Q u) (A u) i else 0:=by
  unfold curvature
  split_ifs with ij
  · subst j
    cases i
    · simp only [sum5,eig,curvExpected,diagonal_antisymmetric,true_diagonal_section]
      rw [GLTT.section_vr up fp F D]
      simp_rw [GLTT.section_va up fp (F u up)]
      norm_num [Fin.sum_univ_three];ring
    · simp only [sum5,eig,curvExpected,diagonal_antisymmetric]
      rw [reversed_vr up fp F D]
      simp_rw [true_diagonal_section,GLTT.section_ra up fp F D]
      norm_num [Fin.sum_univ_three];ring
    · rename_i i
      simp only [sum5,eig,curvExpected,reversed_va up fp (F u up),reversed_ra up fp F]
      simp_rw [true_diagonal_section,GLTT.section_ang up fp (F u up)]
      fin_cases i <;>norm_num [Fin.sum_univ_three] <;>ring
  · simp_rw [off_diag_zero up fp F _ _ _ ij]
    simp [sum5]

#print axioms actual_curvature_all
end AdS5CFT4.Gauge.GLTurningTT
