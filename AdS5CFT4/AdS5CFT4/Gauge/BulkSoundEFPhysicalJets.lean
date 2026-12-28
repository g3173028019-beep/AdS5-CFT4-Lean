import AdS5CFT4.Gauge.BulkSoundEFBackgroundJets
/-! Actual ordinary real-coordinate derivatives of EF complex Fourier
amplitudes, including the two independent radial metric derivatives.
Only the declared differentiability of the actual profile is needed.
These identities connect the raw five-dimensional connection jets to
a genuine local mode, not independent pointwise jet variables. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.EF
open Complex

abbrev World:=Ix→ℝ
def coord(y:World)(a:Ix)(t:ℝ):World:=fun i=>if i=a then t else y i
def partial(P:World→ℂ)(y:World)(a:Ix):ℂ:=
  deriv (fun t=>P (coord y a t)) (y a)
def phase(s p:ℂ)(y:World):ℂ:=Complex.exp (s*(y 0:ℂ)+p*(y 2:ℂ))
def radialMode(s p:ℂ)(Q:ℝ→ℂ)(y:World):ℂ:=phase s p y*Q (y 1)

theorem actual_phase_jet(s p:ℂ)(y:World)(a:Ix):
    HasDerivAt (fun t=>phase s p (coord y a t)) (freq s p a*phase s p y) (y a):=by
  have D(t:ℝ)(c b:ℂ):HasDerivAt (fun x:ℝ=>Complex.exp (c*(x:ℂ)+b))
      (c*Complex.exp (c*(t:ℂ)+b)) t:=by
    apply (((hasDerivAt_id' t).ofReal_comp.const_mul c).add_const b).cexp.congr_deriv
    ring
  fin_cases a
  · simpa [phase,coord,freq] using D (y 0) s (p*(y 2:ℂ))
  · simp [phase,coord,freq];exact hasDerivAt_const _ _
  · have T:=D (y 2) p (s*(y 0:ℂ))
    simpa [phase,coord,freq,add_comm] using T
  · simp [phase,coord,freq];exact hasDerivAt_const _ _
  · simp [phase,coord,freq];exact hasDerivAt_const _ _

theorem actual_radialMode_part {Q:ℝ→ℂ}{y:World}{d:ℂ}
    (dq:HasDerivAt Q d (y 1))(s p:ℂ)(a:Ix):
    partial (radialMode s p Q) y a=phase s p y*(if a=1 then d else freq s p a*Q (y 1)):=by
  unfold partial radialMode
  by_cases ar:a=1
  · subst a
    have D:HasDerivAt (fun t=>phase s p (coord y 1 t)*Q t)
      (phase s p y*d) (y 1):=by
      simpa [freq,phase,coord] using (actual_phase_jet s p y 1).fun_mul dq
    simpa [coord] using D.deriv
  · have D:= (actual_phase_jet s p y a).mul_const (Q (y 1))
    simpa [coord,ar,if_neg, mul_assoc,mul_left_comm,mul_comm] using D.deriv

/-- Each actual normalized metric amplitude has the declared radial
derivative; this is a condition on ordinary functions. -/
def JetDer (J U:ℝ→Jet)(r:ℝ):Prop:=∀i j:Ix,
  HasDerivAt (fun t=>component (J t) i j) (component (U r) i j) r

theorem actual_h_jet {J U:ℝ→Jet}{r:ℝ}(D:JetDer J U r)(i j:Ix):
    HasDerivAt (fun t:ℝ=>h t (J t) i j) (hr r (J r) (U r) i j) r:=by
  have V:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=(hasDerivAt_id' r).ofReal_comp
  unfold h hr
  apply ((V.pow 2).fun_mul (D i j)).congr_deriv
  ring

theorem actual_hr_jet {J U W:ℝ→Jet}{r:ℝ}(D:JetDer J U r)(E:JetDer U W r)(i j:Ix):
    HasDerivAt (fun t:ℝ=>hr t (J t) (U t) i j) (hrr r (J r) (U r) (W r) i j) r:=by
  have V:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=(hasDerivAt_id' r).ofReal_comp
  unfold hr hrr
  apply (((V.const_mul 2).fun_mul (D i j)).fun_add (actual_h_jet E i j)).congr_deriv
  simp [hr,h]
  ring

theorem actual_hPart_jet {J U W:ℝ→Jet}{r:ℝ}(D:JetDer J U r)(E:JetDer U W r)
    (s p:ℂ)(a i j:Ix):
    HasDerivAt (fun t:ℝ=>hPart t s p (J t) (U t) a i j)
      (hSecond r s p (J r) (U r) (W r) 1 a i j) r:=by
  by_cases ar:a=1
  · subst a;simpa [hPart,hSecond] using actual_hr_jet D E i j
  · simpa [hPart,hSecond,ar] using (actual_h_jet D i j).const_mul (freq s p a)

theorem actual_metric_var_part {J U:ℝ→Jet}{y:World}(D:JetDer J U (y 1))
    (s p:ℂ)(a i j:Ix):
    partial (radialMode s p (fun r=>h r (J r) i j)) y a=
      phase s p y*hPart (y 1) s p (J (y 1)) (U (y 1)) a i j:=by
  rw [actual_radialMode_part (actual_h_jet D i j)]
  rfl

theorem actual_metric_var_second {J U W:ℝ→Jet}(D:∀r,JetDer J U r)
    {y:World}(E:JetDer U W (y 1))(s p:ℂ)(a b i j:Ix):
    partial (fun x=>partial (radialMode s p (fun r=>h r (J r) i j)) x b) y a=
      phase s p y*hSecond (y 1) s p (J (y 1)) (U (y 1)) (W (y 1)) a b i j:=by
  simp_rw [actual_metric_var_part (D _)]
  change partial (radialMode s p (fun r=>hPart r s p (J r) (U r) b i j)) y a=_
  rw [actual_radialMode_part (actual_hPart_jet (D _) E s p b i j)]
  by_cases ar:a=1 <;>by_cases br:b=1 <;>simp [ar,br,hPart,hSecond] <;>ring

theorem actual_lowVar_jet {J U W:ℝ→Jet}{r:ℝ}(D:JetDer J U r)(E:JetDer U W r)
    (s p:ℂ)(l i j:Ix):
    HasDerivAt (fun t:ℝ=>lowVar t s p (J t) (U t) l i j)
      (lowVarPart r s p (J r) (U r) (W r) 1 l i j) r:=
  (((actual_hPart_jet D E s p i l j).fun_add (actual_hPart_jet D E s p j l i)).fun_sub
    (actual_hPart_jet D E s p l i j)).div_const 2

theorem actual_connLow_jet {J U W:ℝ→Jet}{r:ℝ}(rn:r≠0)(D:JetDer J U r)(E:JetDer U W r)
    (s p:ℂ)(l i j:Ix):
    HasDerivAt (fun t:ℝ=>connLow t s p (J t) (U t) l i j)
      (connLowPart r s p (J r) (U r) (W r) 1 l i j) r:=by
  have A(m:Ix):HasDerivAt (fun t:ℝ=>h t (J t) l m*Γ t m i j)
      (hr r (J r) (U r) l m*Γ r m i j+h r (J r) l m*Γd r m i j) r:=
    (actual_h_jet D l m).fun_mul (actual_Gamma_jet rn m i j)
  have B:=((((A 0).fun_add (A 1)).fun_add (A 2)).fun_add (A 3)).fun_add (A 4)
  simpa [connLow,connLowPart,S,hPart] using (actual_lowVar_jet D E s p l i j).fun_sub B

theorem actual_connVar_jet {J U W:ℝ→Jet}{r:ℝ}(rn:r≠0)(D:JetDer J U r)(E:JetDer U W r)
    (s p:ℂ)(k i j:Ix):
    HasDerivAt (fun t:ℝ=>connVar t s p (J t) (U t) k i j)
      (connVarPart r s p (J r) (U r) (W r) 1 k i j) r:=by
  let L:=fun t l=>connLow t s p (J t) (U t) l i j
  let DL:=fun l=>connLowPart r s p (J r) (U r) (W r) 1 l i j
  have A(l:Ix):HasDerivAt (fun t=>L t l) (DL l) r:=actual_connLow_jet rn D E s p l i j
  have R:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=(hasDerivAt_id' r).ofReal_comp
  have N:(r:ℂ)≠0:=ofReal_ne_zero.mpr rn
  have B:HasDerivAt (fun t=>L t 0+F t*L t 1)
      (DL 0+Fd r*L r 1+F r*DL 1) r:=by
    apply ((A 0).fun_add ((actual_F_jet rn).fun_mul (A 1))).congr_deriv
    ring
  have C(k:Ix):HasDerivAt (fun t:ℝ=>L t k/(t:ℂ)^2)
      (-2*L r k/r^3+DL k/r^2) r:=by
    apply ((A k).fun_div (R.pow 2) (pow_ne_zero _ N)).congr_deriv
    field_simp [N]
    ring
  fin_cases k <;>simp [connVar,connVarPart,raiseI,raiseDerivative] <;>
    first | exact A 1 | (apply B.congr_deriv;dsimp [L,DL];ring) | (apply (C _).congr_deriv;rfl)

theorem actual_connection_var_part {J U W:ℝ→Jet}{y:World}(rn:y 1≠0)
    (D:JetDer J U (y 1))(E:JetDer U W (y 1))(s p:ℂ)(a k i j:Ix):
    partial (radialMode s p (fun r=>connVar r s p (J r) (U r) k i j)) y a=
      phase s p y*connVarPart (y 1) s p (J (y 1)) (U (y 1)) (W (y 1)) a k i j:=by
  rw [actual_radialMode_part (actual_connVar_jet rn D E s p k i j)]
  by_cases ar:a=1
  · subst a;rfl
  · -- Away from r, all background factors are constant.
    fin_cases k <;>simp [connVarPart,raiseDerivative,connLowPart,lowVarPart,hSecond,
      hPart,ar,connVar,raiseI,connLow,lowVar,S] <;>ring

#print axioms actual_metric_var_second
#print axioms actual_connVar_jet
#print axioms actual_connection_var_part
end AdS5CFT4.Gauge.BulkSound.EF
