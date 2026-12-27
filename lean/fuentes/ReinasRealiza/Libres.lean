import ReinasEnlace.Uno

/-! Un sitio sin nudos. La pareja de la fila identifica el diagrama.
Sólo una de las tres posibilidades utiliza el par fila-columna. -/
namespace ReinasRealiza.Libres
open Finset ReinasCoste ReinasExtraccion ReinasCorrespondencia ReinasRecorte
open ReinasEmpareja ReinasNexos ReinasComponentes ReinasDiscos ReinasInserta
open ReinasMetas.Exterior ReinasRefina ReinasRamas ReinasFibras.Insercion
open ReinasFisica ReinasMarca ReinasUnica ReinasUnica.Bloques
open ReinasNexos.Cadenas ReinasEnlace
open ReinasFisica.Ordinarios (referencia)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2600

inductive Par
  | rc | rd | ra
  deriving DecidableEq

def pareja : Par → Fam → Fam
  | .rc, .R => .C
  | .rc, .C => .R
  | .rc, .D => .A
  | .rc, .A => .D
  | .rd, .R => .D
  | .rd, .D => .R
  | .rd, .C => .A
  | .rd, .A => .C
  | .ra, .R => .A
  | .ra, .A => .R
  | .ra, .C => .D
  | .ra, .D => .C

theorem inv (t : Par) (F : Fam) : pareja t (pareja t F) = F := by
  cases t <;> cases F <;> rfl

theorem sinFijo (t : Par) (F : Fam) : pareja t F ≠ F := by
  cases t <;> cases F <;> decide

theorem resto (t : Par) : ∀ F G : Fam,
    F ≠ .R → F ≠ pareja t .R → G ≠ .R → G ≠ pareja t .R → G ≠ F → G = pareja t F := by
  cases t <;> decide

/-- La imagen de R determina la involución completa. -/
theorem recuperaPar (g : Fam → Fam)
    (hg : ∀ F, g (g F) = F) (hn : ∀ F, g F ≠ F) :
    ∃ t, ∀ F, g F = pareja t F := by
  have hu : ∃ t, g .R = pareja t .R := by
    cases h : g .R with
    | R => exact (hn .R h).elim
    | C => exact ⟨.rc,rfl⟩
    | D => exact ⟨.rd,rfl⟩
    | A => exact ⟨.ra,rfl⟩
  obtain ⟨t,ht⟩ := hu
  refine ⟨t,fun F => ?_⟩
  by_cases hf : F = .R
  · rw [hf,ht]
  by_cases he : F = pareja t .R
  · rw [he,inv,← ht,hg]
  refine resto t F (g F) hf he ?_ ?_ (hn F)
  · intro h
    exact he ((hg F).symm.trans ((congrArg g h).trans ht))
  · intro h
    exact hf ((hg F).symm.trans ((congrArg g (h.trans ht.symm)).trans (hg .R)))

def red (t : Par) : Diagrama where
  q := 1
  dirs
    | 0 => univ
    | _ => ∅
  m := 0
  fam _ := .R
  puertos _ := 0
  marca := none
  par
    | .sitio 0 F => .sitio 0 (pareja t F)
    | p => p
  tipo
    | .sitio 0 _ => .campo
    | _ => .identidad

variable (t : Par)

theorem puerto (p : Puerto) :
    p ∈ (red t).Puertos ↔ ∃ F, p = .sitio 0 F := by
  cases p with
  | marca => simp [marca_mem,red]
  | nudo => simp [nudo_mem,red]
  | sitio i F => cases i <;> simp [sitio_mem,red]

theorem recibe (F : Fam) : Puerto.sitio 0 F ∈ (red t).Puertos :=
  (puerto t _).mpr ⟨F,rfl⟩

theorem fuera (p : Puerto) (hp : p ∉ (red t).Puertos) :
    (red t).par p = p ∧ (red t).tipo p = .identidad := by
  cases p with
  | marca => exact ⟨rfl,rfl⟩
  | nudo => exact ⟨rfl,rfl⟩
  | sitio i F =>
    cases i with
    | zero => exact (hp (recibe t F)).elim
    | succ => exact ⟨rfl,rfl⟩

theorem valida : (red t).Valido := by
  refine ⟨?_,?_,fun k h => (Nat.not_lt_zero k h).elim,
    fun _ _ => ⟨rfl,rfl⟩,?_,?_,fuera t,?_⟩
  · intro i hi
    have he : i = 0 := Nat.lt_one_iff.mp hi
    subst i
    exact .inr (show (univ : Finset Fam).card = 4 by decide)
  · intro i hi
    change 1 ≤ i at hi
    cases i <;> first | omega | rfl
  · intro F hF
    cases hF
  · intro p hp
    obtain ⟨F,rfl⟩ := (puerto t _).mp hp
    refine ⟨recibe t (pareja t F),?_,?_,rfl⟩
    · exact congrArg (Puerto.sitio 0) (inv t F)
    · exact fun e => sinFijo t F (Puerto.sitio.inj e).2
  · intro p hp ht
    obtain ⟨F,rfl⟩ := (puerto t _).mp hp
    cases ht

theorem conexa : (red t).Conexo := by
  refine ⟨⟨_,recibe t .R⟩,?_⟩
  rintro S _ ⟨p,hp,hs⟩ q hq
  obtain ⟨F,rfl⟩ := (puerto t _).mp hp
  obtain ⟨G,rfl⟩ := (puerto t _).mp hq
  exact hs

theorem dosCampos : (red t).k = 2 := by
  have he : ReinasEtiquetas.Siete.extremos (red t) =
      (univ : Finset Fam).image (Puerto.sitio 0) := by
    ext p
    rw [ReinasEtiquetas.Siete.extremos,mem_filter,puerto,mem_image]
    constructor
    · rintro ⟨⟨F,rfl⟩,_⟩
      exact ⟨F,mem_univ _,rfl⟩
    rintro ⟨F,_,rfl⟩
    exact ⟨⟨F,rfl⟩,rfl⟩
  have hc := ReinasTransferencias.Clases.Libre.cuentaExtremos (valida t)
  have hi : Function.Injective (Puerto.sitio 0) := fun _ _ e => (Puerto.sitio.inj e).2
  rw [he,card_image_of_injective _ hi,show (univ : Finset Fam).card = 4 by decide] at hc
  omega

theorem coste : (red t).coste = 1 := by
  have hr : (red t).rango = 0 := Primera.rangoUno (D:=red t) (show 1 ≤ 1 from le_rfl)
  have hf : (red t).f = 0 := by simp [Diagrama.f,red]
  have hx : (red t).xb = 0 := by simp [Diagrama.xb,red]
  norm_num [Diagrama.coste,hr,hf,hx,dosCampos,show (red t).q = 1 from rfl]

theorem admitida : ReinasTriple.Catalogo.admite (red t) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact congrArg (fun k : ℕ => 1+k) (dosCampos t)
  · intro i j
    have h : i = j := Fin.ext (by
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      omega)
    rw [h]
    exact mismo_refl _ _
  · exact fun h => (Nat.one_ne_zero h).elim
  · intro _
    simp [Diagrama.f,red]

theorem viva : red t ∈ Uno.vivos := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
    ⟨?_,admitida t⟩,Nat.one_ne_zero⟩,rfl⟩,?_⟩
  · exact ((sumasFinitas 1 referencia).1.choose_spec.1 _).mpr
      ⟨valida t,conexa t,rfl,coste t⟩
  intro p hp
  obtain ⟨F,rfl⟩ := (puerto t p).mp (mem_filter.mp hp).1
  exact (sinFijo t F).symm

/-- La orientación del enlace se comprueba con el orden real de los puertos. -/
theorem tieneEje : Uno.hay (red t) ↔ t = .rc := by
  constructor
  · rintro ⟨p,hp,he⟩
    obtain ⟨F,rfl⟩ := (puerto t p).mp (mem_filter.mp hp).1
    change Triple.ejes F ∧ Triple.ejes (pareja t F) at he
    cases t <;> cases F <;> simp [Triple.ejes,pareja] at he ⊢
  rintro rfl
  refine ⟨.sitio 0 .R,mem_filter.mpr ⟨recibe _ _,rfl,?_⟩,?_⟩
  · change (Puerto.sitio 0 .R).orden < (Puerto.sitio 0 .C).orden
    decide
  exact ⟨Or.inl rfl,Or.inr rfl⟩


variable {D : Diagrama}

/-- Recuperación sobre la lista original, antes del filtro de enlaces vivos. -/
theorem recupera (h : D ∈ Uno.lista) (hm : D.m = 0) : ∃ t, D = red t := by
  have H := (Uno.forma h).1
  have hv := H.valida
  have hq := H.uno
  have hc : (D.dirs 0).card = 4 := by
    rcases UnSitio.formas H with ⟨_,_,he⟩|⟨he,_⟩
    · exact he
    omega
  have hd : D.dirs 0 = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [hc]; decide)
  have hp (F) : Puerto.sitio 0 F ∈ D.Puertos :=
    (sitio_mem ..).mpr ⟨by omega,by rw [hd]; exact mem_univ _⟩
  have hu (p) (hp : p ∈ D.Puertos) : p = .sitio 0 (D.famP p) := by
    cases p with
    | marca => exact (UnSitio.sinMarca H hp rfl).elim
    | nudo k u =>
      have := ((nudo_mem _ _ _).mp hp).1
      omega
    | sitio i F =>
      have := ((sitio_mem _ _ _).mp hp).1
      rw [show i = 0 by omega]
      rfl
  let g (F : Fam) := D.famP (D.par (.sitio 0 F))
  have hg (F) : D.par (.sitio 0 F) = .sitio 0 (g F) :=
    hu _ (v_par hv (hp F)).1
  have hi (F) : g (g F) = F := by
    have he := (v_par hv (hp F)).2.1
    rw [hg,hg] at he
    exact (Puerto.sitio.inj he).2
  have hn (F) : g F ≠ F := by
    intro he
    exact (v_par hv (hp F)).2.2.1 ((hg F).trans (congrArg (Puerto.sitio 0) he))
  have ht (F) : D.tipo (.sitio 0 F) = .campo := by
    cases e : D.tipo (.sitio 0 F) with
    | campo => rfl
    | identidad => exact (hn F (v_ident hv (hp F) e).1).elim
  obtain ⟨u,he⟩ := recuperaPar g hi hn
  have heq (p) : D.par p = (red u).par p ∧ D.tipo p = (red u).tipo p := by
    by_cases hv' : p ∈ (red u).Puertos
    · obtain ⟨F,rfl⟩ := (puerto u p).mp hv'
      exact ⟨(hg F).trans (congrArg (Puerto.sitio 0) (he F)),ht F⟩
    have ha : p ∉ D.Puertos := fun h => hv' ((puerto u p).mpr ⟨_,hu _ h⟩)
    obtain ⟨h₁,h₂⟩ := v_fuera hv ha
    obtain ⟨h₃,h₄⟩ := fuera u p hv'
    exact ⟨h₁.trans h₃.symm,h₂.trans h₄.symm⟩
  refine ⟨u,Diagrama.ext hq ?_ hm ?_ ?_ H.vacio
    (funext fun p => (heq p).1) (funext fun p => (heq p).2)⟩
  · funext i
    cases i with
    | zero => exact hd
    | succ i => exact v_dirs hv (by omega)
  · exact funext fun i => (v_norm hv (κ:=i) (by omega)).2
  · exact funext fun i => (v_norm hv (κ:=i) (by omega)).1

theorem inyectiva : Function.Injective red := by
  intro u v he
  have hp := congrArg (fun d => Diagrama.par d (.sitio 0 .R)) he
  change Puerto.sitio 0 (pareja u .R) = Puerto.sitio 0 (pareja v .R) at hp
  cases u <;> cases v <;> simp [pareja] at hp ⊢

theorem axial :
    (Uno.conEje.filter fun D => D.m = 0) = {red .rc} := by
  ext D
  rw [mem_filter,Uno.conEje,mem_filter,mem_singleton]
  constructor
  · rintro ⟨⟨hv,he⟩,hm⟩
    obtain ⟨u,rfl⟩ := recupera (mem_filter.mp hv).1 hm
    exact congrArg red ((tieneEje u).mp he)
  rintro rfl
  exact ⟨⟨viva _,(tieneEje _).mpr rfl⟩,rfl⟩

theorem oblicuos :
    (Uno.sinEje.filter fun D => D.m = 0) = {red .rd,red .ra} := by
  ext D
  rw [mem_filter,Uno.sinEje,mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨⟨hv,he⟩,hm⟩
    obtain ⟨u,rfl⟩ := recupera (mem_filter.mp hv).1 hm
    cases u with
    | rc => exact (he ((tieneEje _).mpr rfl)).elim
    | rd => exact Or.inl rfl
    | ra => exact Or.inr rfl
  rintro (rfl|rfl)
  · exact ⟨⟨viva .rd,mt (tieneEje .rd).mp (by decide)⟩,rfl⟩
  · exact ⟨⟨viva .ra,mt (tieneEje .ra).mp (by decide)⟩,rfl⟩

theorem conEje : (Uno.conEje.filter fun D => D.m = 0).card = 1 := by
  rw [axial,card_singleton]

theorem sinEje : (Uno.sinEje.filter fun D => D.m = 0).card = 2 := by
  have hn : red .rd ≠ red .ra := fun h => (by decide : Par.rd ≠ Par.ra) (inyectiva h)
  rw [oblicuos,card_pair hn]

end
end ReinasRealiza.Libres
