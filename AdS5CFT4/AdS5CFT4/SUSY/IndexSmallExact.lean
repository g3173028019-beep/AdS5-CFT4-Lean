import AdS5CFT4.SUSY.IndexSmallAccuracy
/-! Actual finite SU(2) Haar-integral asymptotics. No assumption that the
infinite winding series or the holonomy integral equals a formal jet:
the uniform O(|t|⁷) error is propagated through exponential and Haar. -/
noncomputable section
namespace AdS5CFT4.SUSY.IndexSmall
open IndexHaar IndexCardy MeasureTheory Set
open AdS4CFT3.D4FluxIndexHaarProjection
def amp(p:ℂ×Tor 2):ℂ:=e0 (A p.2)+p.1*e1 (A p.2)+p.1^2*e2 (A p.2) (B p.2)+
   p.1^3*e3 (A p.2)+p.1^4*e4 (A p.2) (B p.2) (C3 p.2)
def jet(t:ℂ)(x:Tor 2):ℂ:=exponentJet (A x) (B x) (C3 x) t
def P(z:ℂ):ℂ:=1+z+z^2/2+z^3/6
def errorPoly(p:ℂ×Tor 2):ℂ:=
  let a:=A p.2;let b:=B p.2;let c:=C3 p.2;let t:=p.1
  let x:=e0 a;let y:=e1 a;let z:=e2 a b;let v:=e3 a;let w:=e4 a b c
  let Q:=z+t*v+t^2*w
  let R:=y+t*Q
  let U:=x+t*R
  (2*x*(v+t*w)+2*y*Q+t*Q^2)/2+R*(U^2+U*x+x^2)/6
lemma amp_cont:Continuous amp:=by
  have ha:Continuous A:=adj_cont 1
  have hb:Continuous B:=adj_cont 2
  have hc:Continuous C3:=adj_cont 3
  unfold amp e0 e1 e2 e3 e4
  fun_prop (disch:=assumption)
lemma err_cont:Continuous errorPoly:=by
  have ha:Continuous A:=adj_cont 1
  have hb:Continuous B:=adj_cont 2
  have hc:Continuous C3:=adj_cont 3
  unfold errorPoly e0 e1 e2 e3 e4
  fun_prop (disch:=assumption)
lemma errorPoly_read(t:ℂ)(x:Tor 2):
    P (jet t x)-peJet (A x) (B x) (C3 x) t=t^7*errorPoly (t,x):=by
  simp [P,jet,errorPoly,exponentJet,peJet,polyF,e0,e1,e2,e3,e4];ring
lemma exp_poly_bound {z:ℂ}(H:‖z‖≤1):‖Complex.exp z-P z‖≤‖z‖^4:=by
  have Q:=Complex.exp_bound H (n:=4) (by decide)
  simp [P,Finset.sum_range_succ] at Q ⊢
  norm_num at Q
  convert Q.trans (show ‖z‖^4*(5/96:ℝ)≤‖z‖^4 by nlinarith [pow_nonneg (norm_nonneg z) 4]) using 1 <;>ring
lemma P_lipschitz {z w:ℂ}(Z:‖z‖≤1)(W:‖w‖≤1):‖P z-P w‖≤3*‖z-w‖:=by
  have E:P z-P w=(z-w)*(1+(z+w)/2+(z^2+z*w+w^2)/6):=by unfold P;ring
  rw [E,norm_mul]
  have Q:‖1+(z+w)/2+(z^2+z*w+w^2)/6‖≤3:=by
    have A:=norm_add_le z w
    have B:=norm_add_le (z^2) (z*w)
    have C:=norm_add_le (z^2+z*w) (w^2)
    have D:=norm_add_le (1:ℂ) ((z+w)/2)
    have E:=norm_add_le (1+(z+w)/2) ((z^2+z*w+w^2)/6)
    simp only [norm_pow,norm_mul,norm_div,norm_one,Complex.norm_ofNat] at *
    nlinarith [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr Z),
      mul_nonneg (norm_nonneg w) (sub_nonneg.mpr W),
      mul_le_mul Z W (norm_nonneg _) (by norm_num)]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left Q (norm_nonneg (z-w))
/-- Pure complex inequality; all physical functions are passed as scalars
so the compact-domain argument need not unfold their infinite series. -/
lemma finish_bound {l e p:ℂ}{r C D F:ℝ}
    (hr:0≤r)(h1:r≤1)(Cp:0<C)(Dp:0<D)(Fp:0<F)
    (V:(C+D)*r≤1)(J:‖e‖≤D*r^2)(err:‖l-e‖≤C*r^7)
    (T3:‖P e-p‖≤F*r^7):
    ‖Complex.exp l-p‖≤((C+D)^4+3*C+F)*r^7:=by
  have h72:r^7≤r^2:=pow_le_pow_of_le_one hr h1 (by decide)
  have h21:r^2≤r:=by simpa [pow_two] using mul_le_mul_of_nonneg_left h1 hr
  have CD:0≤C+D:=add_nonneg Cp.le Dp.le
  have LB0:=norm_add_le (l-e) e
  rw [sub_add_cancel] at LB0
  have LB:‖l‖≤(C+D)*r^2:=calc
    _≤‖l-e‖+‖e‖:=LB0
    _≤C*r^7+D*r^2:=add_le_add err J
    _≤C*r^2+D*r^2:=add_le_add (mul_le_mul_of_nonneg_left h72 Cp.le) le_rfl
    _=_:=(add_mul _ _ _).symm
  have BL:‖l‖≤1:=LB.trans ((mul_le_mul_of_nonneg_left h21 CD).trans V)
  have BJ:‖e‖≤1:=J.trans ((mul_le_mul_of_nonneg_left h21 Dp.le).trans
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left Cp.le) hr).trans V))
  have T1:‖Complex.exp l-P l‖≤(C+D)^4*r^7:=calc
    _≤‖l‖^4:=exp_poly_bound BL
    _≤((C+D)*r^2)^4:=pow_le_pow_left₀ (norm_nonneg l) LB _
    _=(C+D)^4*r^8:=by ring
    _≤_:=mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr h1 (by decide)) (pow_nonneg CD _)
  have T2:‖P l-P e‖≤3*C*r^7:=calc
    _≤3*‖l-e‖:=P_lipschitz BL BJ
    _≤3*(C*r^7):=mul_le_mul_of_nonneg_left err (by norm_num)
    _=_:=by ring
  have E:Complex.exp l-p=(Complex.exp l-P l)+(P l-P e)+(P e-p):=by abel
  rw [E]
  calc _≤‖(Complex.exp l-P l)+(P l-P e)‖+‖P e-p‖:=norm_add_le _ _
       _≤‖Complex.exp l-P l‖+‖P l-P e‖+‖P e-p‖:=
          add_le_add_right (norm_add_le _ _) _
       _≤(C+D)^4*r^7+3*C*r^7+F*r^7:=add_le_add (add_le_add T1 T2) T3
       _=_:=by ring

theorem uniform_integrand:
    ∃ δ C:ℝ,0<δ ∧ δ≤1/2 ∧ 0<C ∧
      ∀t x,‖t‖≤δ→‖Complex.exp (L t x)-peJet (A x) (B x) (C3 x) t‖≤C*‖t‖^7:=by
  obtain ⟨C,Cpos,CE⟩:=uniform_exponent_error
  obtain ⟨D,Dpos,DE⟩:=compactBound amp (fun p _=>amp_cont.continuousAt)
  obtain ⟨F,Fpos,FE⟩:=compactBound errorPoly (fun p _=>err_cont.continuousAt)
  let δ:ℝ:=min (1/2) (1/(C+D+1))
  have δp:0<δ:=lt_min (by norm_num) (by positivity)
  have δh:δ≤1/2:=min_le_left _ _
  refine ⟨δ,(C+D)^4+3*C+F,δp,δh,by positivity,fun t x H=>?_⟩
  have Hh:‖t‖≤1/2:=H.trans δh
  have h1:‖t‖≤1:=by linarith
  have J:‖jet t x‖≤D*‖t‖^2:=by
    change ‖t^2*amp (t,x)‖≤_
    rw [norm_mul,norm_pow,mul_comm D]
    exact mul_le_mul_of_nonneg_left (DE t x Hh) (sq_nonneg _)
  have err:‖L t x-jet t x‖≤C*‖t‖^7:=CE t x Hh
  have V:(C+D)*‖t‖≤1:=by
    have T:‖t‖≤1/(C+D+1):=H.trans (min_le_right _ _)
    have Q:‖t‖*(C+D+1)≤1:=(le_div_iff₀ (by positivity)).mp T
    nlinarith [norm_nonneg t]
  have T3:‖P (jet t x)-peJet (A x) (B x) (C3 x) t‖≤F*‖t‖^7:=by
    rw [errorPoly_read,norm_mul,norm_pow,mul_comm F]
    exact mul_le_mul_of_nonneg_left (FE t x Hh) (pow_nonneg (norm_nonneg _) _)
  exact finish_bound (norm_nonneg t) h1 Cpos Dpos Fpos V J err T3
def trueIndex(t:ℂ):ℂ:=project (fun x=>Complex.exp (L t x))
theorem rank_two_index:
    ∃ δ M:ℝ,0<δ ∧ 0<M ∧ ∀t:ℂ,‖t‖≤δ→
      ‖trueIndex t-(1+6*t^4-6*t^5-7*t^6)‖≤M*‖t‖^7:=by
  obtain ⟨δ,C,Hδ,Hδh,HC,HU⟩:=uniform_integrand
  obtain ⟨K,Kb⟩:=(isCompact_univ (X:=Tor 2)).exists_bound_of_continuousOn weight_cont.continuousOn
  let M:=max K 1*C
  refine ⟨δ,M,Hδ,by dsimp [M];exact mul_pos ((by norm_num:0<(1:ℝ)).trans_le (le_max_right _ _)) HC,fun t H=>?_⟩
  have hL:Continuous (fun x=>Complex.exp (L t x)):=Complex.continuous_exp.comp (L_cont (H.trans Hδh))
  have hP:Continuous (fun x=>peJet (A x) (B x) (C3 x) t):=by
    have ha:Continuous A:=adj_cont 1
    have hb:Continuous B:=adj_cont 2
    have hc:Continuous C3:=adj_cont 3
    unfold peJet;fun_prop (disch:=assumption)
  have I (F:Tor 2→ℂ)(HF:Continuous F):Integrable (fun x=>density x*F x) (probability (Fin 2)):=
    (weight_cont.mul HF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [←true_projected_jet t,trueIndex];unfold project
  rw [←integral_sub (I _ hL) (I _ hP)]
  have N:∀ᵐ x ∂probability (Fin 2), ‖density x*Complex.exp (L t x)-density x*peJet (A x) (B x) (C3 x) t‖≤M*‖t‖^7:=
    ae_of_all _ fun x=>by
      rw [←mul_sub,norm_mul]
      unfold M
      calc _≤max K 1*(C*‖t‖^7):=mul_le_mul ((Kb x (Set.mem_univ _)).trans (le_max_left _ _)) (HU t x H) (norm_nonneg _) ((by norm_num: (0:ℝ)≤1).trans (le_max_right _ _))
           _=_:=by ring
  simpa using norm_integral_le_of_norm_le_const N
#print axioms uniform_integrand
#print axioms rank_two_index
end AdS5CFT4.SUSY.IndexSmall
