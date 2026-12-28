import AdS5CFT4.Perturbative.QSCNLOMuGammaShift

/-! One actual external-sheet Γ′ μ representative solving
the complete first small-spin inhomogeneous i-shift system.
The inverse-coordinate atoms are the very same as the proven
physical bank-valued solution. All noninteger imaginary
strips are allowed, not only a remote upper-half-plane limit. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.NLOLaurent
open Complex Real
open AdS5CFT4.Perturbative.QSC (Mu matrix)
open AdS5CFT4.Perturbative.QSC.GammaPrime (imStrip imStrip_slit)
open AdS5CFT4.Perturbative.QSC.ShortCut (exterior exterior_spec)
open AdS5CFT4.Perturbative.QSC.SmallSpin
 (uniformU speriod speriod_shift besselA besselB yy yy_shift primU primU_shift poly13 poly13_shift
    Arem Brem Crem Drem disc all_source_rows coordinate_matrix_shift)
set_option backward.isDefEq.respectTransparency false

def ge12(g:ℝ)(G:0<g)(ε u:ℂ):ℂ:=
  let c:=2*π*g
  ε^2*((besselA c+besselB c)*gammaExterior g (wpow 1) u+
    gammaExterior g (aData c (by positivity)) u-
    speriod u*gammaExterior g (wpow 2) u)

def ge13(g:ℝ)(ε u:ℂ):ℂ:=
  ε^2*(poly13 g u-2*gammaExterior g (wpow 2) u)

def ge14(g:ℝ)(G:0<g)(ε u:ℂ):ℂ:=
  let c:=2*π*g
  (-ge12 g G ε u)+ε^2*(gammaExterior g (bData c (by positivity)) u+
    besselA c*primU g u-speriod u*yy u)

def ge24(g:ℝ)(G:0<g)(ε u:ℂ):ℂ:=
  let c:=2*π*g
  ε^2*((besselA c)^2*yy u+gammaExterior g (cData c (by positivity)) u+
    speriod u*((besselB c-besselA c)*gammaExterior g (wpow 1) u+
      gammaExterior g (dData c (by positivity)) u))

def ge34(g:ℝ)(G:0<g)(ε u:ℂ):ℂ:=2*ge14 g G ε u+speriod u*ge13 g ε u

def gammaMu(g:ℝ)(G:0<g)(ε u:ℂ):Mu:=
  ⟨ge12 g G ε u,ge13 g ε u,ge14 g G ε u,ge24 g G ε u,ge34 g G ε u⟩

theorem ge_exterior_ne(g:ℝ)(G:0<g){u:ℂ}{k:ℤ}(U:u∈imStrip k):exterior g u≠0:=
  norm_pos_iff.mp (lt_trans zero_lt_one (exterior_spec g u G (imStrip_slit g U)).1)

theorem ge_phys_sum(g:ℝ)(G:0<g){u:ℂ}{k:ℤ}(U:u∈imStrip k):
    exterior g u+(exterior g u)⁻¹=u/(g:ℂ):=by
  have E:= (exterior_spec g u G (imStrip_slit g U)).2
  change (g:ℂ)*(exterior g u+(exterior g u)⁻¹)=u at E
  exact (eq_div_iff (Complex.ofReal_ne_zero.mpr G.ne')).2 (by rwa [mul_comm])

theorem ge_phys_period(g:ℝ)(G:0<g){u:ℂ}{k:ℤ}(U:u∈imStrip k):
    Complex.sinh (((2*π*g:ℝ):ℂ)*(exterior g u+(exterior g u)⁻¹))=speriod u:=by
  rw [ge_phys_sum g G U]
  unfold speriod
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr G.ne']
theorem ge12_shift(g:ℝ)(G:0<g)(ε:ℂ){u:ℂ}{k:ℤ}(U:u∈imStrip k):
    ge12 g G ε (u+I)-ge12 g G ε u=disc (2*Real.pi*g) ε (exterior g u) 0 1:=by
  let c:=2*Real.pi*g
  have C:0<c:=by dsimp [c];positivity
  have Z:exterior g u≠0:=ge_exterior_ne g G U
  have H:ge12 g G ε (u+I)-ge12 g G ε u=ε^2*((besselA c+besselB c)*(gammaExterior g (wpow 1) (u+I)-gammaExterior g (wpow 1) u)+
    (gammaExterior g (aData c C) (u+I)-gammaExterior g (aData c C) u)-
    speriod u*(gammaExterior g (wpow 2) (u+I)-gammaExterior g (wpow 2) u)):=by
      unfold ge12
      dsimp only [c]
      rw [speriod_shift]
      ring
  rw [H,gamma_wpow_shift g G U 1 (by decide),gamma_aData_shift g G U c C,
    gamma_wpow_shift g G U 2 (by decide)]
  have R:=(all_source_rows c ε (exterior g u) C Z).1
  change _=disc c ε (exterior g u) 0 1
  rw [R]
  change _=ε^2*((besselA c+besselB c)*(exterior g u)⁻¹+((exterior g u)⁻¹)^2*Arem c ((exterior g u)⁻¹)-
    Complex.sinh (((2*Real.pi*g:ℝ):ℂ)*(exterior g u+(exterior g u)⁻¹))*((exterior g u)⁻¹)^2)
  rw [ge_phys_period g G U]
  ring

theorem ge14_shift(g:ℝ)(G:0<g)(ε:ℂ){u:ℂ}{k:ℤ}(U:u∈imStrip k):
    ge14 g G ε (u+I)-ge14 g G ε u=disc (2*Real.pi*g) ε (exterior g u) 0 3:=by
  let c:=2*Real.pi*g
  have C:0<c:=by dsimp [c];positivity
  have Z:exterior g u≠0:=ge_exterior_ne g G U
  have H:ge14 g G ε (u+I)-ge14 g G ε u= -(ge12 g G ε (u+I)-ge12 g G ε u)+
    ε^2*((gammaExterior g (bData c C) (u+I)-gammaExterior g (bData c C) u)+
      besselA c*(primU g (u+I)-primU g u)-speriod u*(yy (u+I)-yy u)):=by
      unfold ge14
      dsimp only [c]
      rw [speriod_shift]
      ring
  rw [H,ge12_shift g G ε U,gamma_bData_shift g G U c C,
    primU_shift g G,yy_shift]
  have R:=(all_source_rows c ε (exterior g u) C Z).2.2.1
  change _=disc c ε (exterior g u) 0 3
  rw [R]
  change _= -disc c ε (exterior g u) 0 1+ε^2*(((exterior g u)⁻¹)^2*Brem c ((exterior g u)⁻¹)+
    besselA c*(exterior g u+(exterior g u)⁻¹)-Complex.sinh (((2*Real.pi*g:ℝ):ℂ)*(exterior g u+(exterior g u)⁻¹)))
  rw [ge_phys_period g G U,ge_phys_sum g G U]
  ring

theorem ge24_shift(g:ℝ)(G:0<g)(ε:ℂ){u:ℂ}{k:ℤ}(U:u∈imStrip k):
    ge24 g G ε (u+I)-ge24 g G ε u=disc (2*Real.pi*g) ε (exterior g u) 1 3:=by
  let c:=2*Real.pi*g
  have C:0<c:=by dsimp [c];positivity
  have Z:exterior g u≠0:=ge_exterior_ne g G U
  have H:ge24 g G ε (u+I)-ge24 g G ε u=ε^2*((besselA c)^2*(yy (u+I)-yy u)+
    (gammaExterior g (cData c C) (u+I)-gammaExterior g (cData c C) u)+
    speriod u*((besselB c-besselA c)*(gammaExterior g (wpow 1) (u+I)-gammaExterior g (wpow 1) u)+
      (gammaExterior g (dData c C) (u+I)-gammaExterior g (dData c C) u))):=by
      unfold ge24
      dsimp only [c]
      rw [speriod_shift]
      ring
  rw [H,yy_shift,gamma_wpow_shift g G U 1 (by decide),
    gamma_cData_shift g G U c C,gamma_dData_shift g G U c C]
  have R:=(all_source_rows c ε (exterior g u) C Z).2.2.2.2.1
  change _=disc c ε (exterior g u) 1 3
  rw [R]
  change _=ε^2*((besselA c)^2+((exterior g u)⁻¹)^2*Crem c ((exterior g u)⁻¹)+
    Complex.sinh (((2*Real.pi*g:ℝ):ℂ)*(exterior g u+(exterior g u)⁻¹))*
      ((besselB c-besselA c)*(exterior g u)⁻¹+((exterior g u)⁻¹)^2*Drem c ((exterior g u)⁻¹)))
  rw [ge_phys_period g G U]
  ring

theorem ge13_shift(g:ℝ)(G:0<g)(ε:ℂ){u:ℂ}{k:ℤ}(U:u∈imStrip k):
    ge13 g ε (u+I)-ge13 g ε u=disc (2*π*g) ε (exterior g u) 0 2:=by
  let z:=exterior g u
  have Z:z≠0:=ge_exterior_ne g G U
  have A:=AdS5CFT4.Perturbative.QSC.SmallSpin.actual_mu13_discontinuity (2*π*g) ε z Z
  change disc (2*π*g) ε z 0 2=ε^2*(z^2-(z⁻¹)^2) at A
  rw [A]
  unfold ge13
  rw [show ε^2*(poly13 g (u+I)-2*gammaExterior g (wpow 2) (u+I))-
    ε^2*(poly13 g u-2*gammaExterior g (wpow 2) u)=
    ε^2*((poly13 g (u+I)-poly13 g u)-2*(gammaExterior g (wpow 2) (u+I)-gammaExterior g (wpow 2) u)) by ring,
    poly13_shift g u G,gamma_wpow_shift g G U 2 (by decide),←ge_phys_sum g G U]
  change ε^2*((z+z⁻¹)^2-2-2*(z⁻¹)^2)=_
  field_simp [Z]
  ring

theorem ge34_shift(g:ℝ)(G:0<g)(ε:ℂ){u:ℂ}{k:ℤ}(U:u∈imStrip k):
    ge34 g G ε (u+I)-ge34 g G ε u=disc (2*Real.pi*g) ε (exterior g u) 2 3:=by
  let c:=2*Real.pi*g
  have C:0<c:=by dsimp [c];positivity
  have Z:exterior g u≠0:=ge_exterior_ne g G U
  unfold ge34
  rw [speriod_shift]
  have R:=(all_source_rows c ε (exterior g u) C Z).2.2.2.2.2
  change _=disc c ε (exterior g u) 2 3
  rw [R]
  change _=2*disc c ε (exterior g u) 0 3+
    Complex.sinh (((2*Real.pi*g:ℝ):ℂ)*(exterior g u+(exterior g u)⁻¹))*disc c ε (exterior g u) 0 2
  rw [ge_phys_period g G U,←ge14_shift g G ε U,←ge13_shift g G ε U]
  ring

theorem gammaMu_full_shift(g:ℝ)(G:0<g)(ε:ℂ){u:ℂ}{k:ℤ}(U:u∈imStrip k):
    ∀i j:Fin 4,matrix (gammaMu g G ε (u+I)) i j-matrix (gammaMu g G ε u) i j=
      disc (2*π*g) ε (exterior g u) i j:=by
  apply coordinate_matrix_shift
  · exact ge12_shift g G ε U
  · exact ge13_shift g G ε U
  · exact ge14_shift g G ε U
  · exact ge24_shift g G ε U
  · exact ge34_shift g G ε U
  · exact (all_source_rows _ ε _ (by positivity) (ge_exterior_ne g G U)).2.2.2.1
  · intro i j;unfold disc;ring
  · intro i;unfold disc;ring

#print axioms gammaMu_full_shift
end AdS5CFT4.Perturbative.QSC.NLOLaurent
