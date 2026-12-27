import ReinasEmpareja.Marca

/-! Una única inserción en el catálogo de redes, en grado auxiliar uno.
Las identidades de la cadena se leen antes de sumar las asignaciones.
Una vuelta al mismo nudo por dos identidades sólo lee la diagonal de H. -/
namespace ReinasEmpareja.Vacio
open Finset ReinasRecorte ReinasCorrespondencia ReinasExtraccion ReinasInserta
open ReinasMarca ReinasUnica ReinasComponentes ReinasDiscos
open ReinasCoste (Diagrama Tablero Puerto Tipo sumasFinitas v_par sitio_mem nudo_mem marca_mem)
open ReinasFibras.Insercion ReinasUnica.Bloques ReinasRamas
open ReinasMetas.Exterior ReinasRefina
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 2400

section
variable {D : Diagrama}

theorem libresLe (A : Ficha D) (hv : D.Valido) : (libres A).card ≤ D.f := by
  apply card_le_card
  intro k hk
  obtain ⟨hk,h⟩ := mem_filter.mp hk
  refine mem_filter.mpr ⟨hk,?_⟩
  rintro ⟨i,F,t,hi,hF,ht,he⟩
  obtain ⟨hm,hp,_,hc⟩ := v_par hv ((sitio_mem D i F).mpr ⟨hi,hF⟩)
  rw [he] at hm hp hc
  rcases h t ((nudo_mem D k t).mp hm).2 with hd | hd
  · exact (by simp [hc,ht] : D.tipo (.nudo k t) ≠ .campo) hd.1
  · exact (by simp [hp] : D.par (.nudo k t) ≠ .marca) hd.2

/-- Una sola inserción cuadrática distingue una arista. Las demás
aportan un campo elemental cada una. -/
theorem cadenaUno (A : Ficha D) (hq : D.q = 0) (ha : gradoSitios A = 1) :
    ∃ p ∈ enlaces D, longitud (A.cadena p) = 1 ∧
      paresElementales A + 1 = D.k + (tramos (A.cadena p)).card := by
  have hs : (∑ i, (A.orden i + 1)) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    exact (show False by have := i.isLt; omega).elim
  unfold gradoSitios at ha
  rw [hs,zero_add,sum_add_distrib] at ha
  have he : ∃ p ∈ enlaces D, longitud (A.cadena p) ≠ 0 := by
    by_contra! hn
    have hz (p) (hp : p ∈ enlaces D) : (A.cadena p).sitios.sum = 0 := by
      rw [List.length_eq_zero_iff.mp (hn p hp),List.sum_nil]
    rw [sum_eq_zero hn,sum_eq_zero hz] at ha
    contradiction
  obtain ⟨p,hp,hn⟩ := he
  rw [← add_sum_erase _ _ hp] at ha
  have hz : (∑ q ∈ (enlaces D).erase p, longitud (A.cadena q)) = 0 := by omega
  have hq' (q) (hq' : q ∈ (enlaces D).erase p) : (tramos (A.cadena q)).card = 1 := by
    have hl := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz q hq'
    simp [tramos,hl]
  refine ⟨p,hp,by omega,?_⟩
  unfold paresElementales
  rw [← add_sum_erase _ _ hp,sum_congr rfl hq',sum_const,smul_eq_mul,mul_one,
    card_erase_of_mem hp]
  have hc : D.k = (enlaces D).card := rfl
  have := card_pos.mpr (show (enlaces D).Nonempty from ⟨p,hp⟩)
  omega

end

section
variable {T : Tablero} {X : Campos T} {D : Diagrama}

def SinVuelta (L : Etiquetas X) : Prop :=
  ∀ i (x : (X.campo i i).indice), longitud (L.campo i i x) = 1 →
    tramos (L.campo i i x) = ∅ → (X.campo i i).peso x = 0

theorem vueltaPar {L : Etiquetas X} (h : SinVuelta L)
    (e : ℝ) (i j : Linea) (t : Tipo) (a b : Bool)
    (he : j = i) (ht : t = .campo) (ha : a = true) (hb : b = true) :
    ∀ x, longitud (codigoParZ L e i j t a b x) = 1 →
      tramos (codigoParZ L e i j t a b x) = ∅ →
      (paqueteParZ (X:=X) e i j t a b).peso x = 0 := by
  subst j t a b
  exact h i

theorem vueltaRed {L : Etiquetas X} (h : SinVuelta L)
    (i : (redAbierta X D).indice) (k t u : ℕ)
    (hp : Puerto.nudo k t ∈ enlaces D) (he : D.par (.nudo k t) = .nudo k u)
    (hl : longitud ((fichasRed L D i).cadena (.nudo k t)) = 1)
    (ht : tramos ((fichasRed L D i).cadena (.nudo k t)) = ∅) :
    (redAbierta X D).peso i = 0 := by
  obtain ⟨pos,lam,mu,b,a⟩ := i
  let p := Puerto.nudo k t
  have hp' : p ∈ D.primeros := mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.2⟩
  have hh : ∀ x, longitud (leePuerto L D pos lam mu p x) = 1 →
      tramos (leePuerto L D pos lam mu p x) = ∅ →
      (parAbierto X D pos lam mu p).peso x = 0 :=
    vueltaPar h (D.entrada T pos lam mu p) (D.lineaP T pos lam mu p)
      (D.lineaP T pos lam mu (D.par p)) (D.tipo p) p.esNudo (D.par p).esNudo
      (by simp [p,he,Diagrama.lineaP]) (mem_filter.mp hp).2.1 rfl
      (by simp [p,he,Puerto.esNudo])
  have hc : (fichasRed L D ⟨pos,lam,mu,b,a⟩).cadena p =
      leePuerto L D pos lam mu p (a ⟨p,hp'⟩) := by
    change (if h : p ∈ D.primeros then leePuerto L D pos lam mu p (a ⟨p,h⟩)
      else elemental) = _
    rw [dif_pos hp']
  rw [hc] at hl ht
  have hz : (∏ q : D.primeros, (parAbierto X D pos lam mu q).peso (a q)) = 0 :=
    prod_eq_zero (mem_univ (⟨p,hp'⟩ : D.primeros)) (hh _ hl ht)
  simp only [redAbierta,escalaPaq,unePaq,terminoAbierto,cruzaPaq,prodPaq,hz,mul_zero]

end

theorem diagonalCamino {ι : Type} (S R C : Finset Linea) (s ρ : ℝ) (N : ℕ)
    (I : Finset ι) (Y : Linea → Linea → ι → ℂ → ℂ)
    (hy : ∀ i a, Y i i a = fun _ => 0) (i : Linea) :
    let β := tramosTorres R C s
    let δ : GradosH (hPaq ρ N I Y) := fun _ _ q => q.1
    let E := eTorres R C s
    ∀ x, longitud (leeArista S E β δ N i i x) = 1 →
      tramos (leeArista S E β δ N i i x) = ∅ →
      (arista S E (pTorres R C s) (hPaq ρ N I Y) N i i).peso x = 0 := by
  intro β δ E x hl ht
  rw [longitudArista] at hl
  obtain ⟨l,x⟩ := x
  change l = 1 at hl
  subst l
  change tramos (leeCamino S β δ 1 i i x) = ∅ at ht
  change (-1:ℂ)^0 * (camino S (pTorres R C s) (hPaq ρ N I Y) 1 i i).peso x = 0
  obtain ⟨k,⟨j,u,v⟩,w⟩ := x
  let c := leeCamino S β δ 1 i i ⟨k,⟨j,u,v⟩,w⟩
  have ht' (d : ℕ) (hd : d ≤ 1) : c.usaCampo d ≠ true := by
    intro he
    have hm : d ∈ tramos c :=
      mem_filter.mpr ⟨mem_range.mpr (by change d < 1+1; omega),Or.inr he⟩
    change tramos c = ∅ at ht
    rw [ht] at hm
    simp at hm
  have hu : u.1 = 0 := by
    have h : β i j u ≠ true := ht' 0 (by decide)
    simpa [β,tramosTorres] using h
  have hw : w.1 = 0 := by
    have h : β k i w ≠ true := ht' 1 (by decide)
    simpa [β,tramosTorres] using h
  change (-1:ℂ)^0 * (((pTorres R C s i j).peso u * (hPaq ρ N I Y j k).peso v) *
    (pTorres R C s k i).peso w) = 0
  obtain ⟨a,u⟩ := u
  obtain ⟨b,w⟩ := w
  change a = 0 at hu
  change b = 0 at hw
  subst a b
  by_cases hj : i = j
  · subst j
    by_cases hk : k = i
    · subst k
      simp [hPaq,jetsPaq,escalon,hy,jetNulo]
    · simp [pTorres,unePaq,atomoPaq,hk]
  · simp [pTorres,unePaq,atomoPaq,hj]

variable {n s J p : ℕ} {L R C D : Finset ℕ} {B b K r : ℝ}
    {w : Finset ℕ → ℂ → ℂ}

theorem sinVuelta (Y : DatosRama n s J p b B K r D L R C w) :
    SinVuelta (Balance.motor Y).etiquetas := by
  exact diagonalCamino (soporte n L) (soporte n R) (soporte n C) (s:ℝ)
    (2*r) (ordenInsercion J n) (fibrasFila (catalogo n D) L)
    (columnasGram (columna n) (viva L Y.x)) (by intro i a; funext z; simp [columnasGram])

section
variable {T : Tablero} {X : Campos T}

/-- La cancelación ocurre en cada asignación etiquetada, con independencia
de que esté presente la marca. En particular no cambia al agrupar por coste. -/
theorem redesUno {L' : Etiquetas X} (h : SinVuelta L') (S : Finset Diagrama)
    (hS : ∀ d ∈ S, d.Valido ∧ d.Conexo) :
    redes X (grados (fichasRed L')) S 1 1 = 0 := by
  unfold redes
  refine sum_eq_zero fun d hd => ?_
  obtain ⟨hv,hc⟩ := hS d hd
  unfold porGrados
  refine sum_eq_zero fun i hi => ?_
  let A := fichasRed L' d i
  have he : (gradoSitios A, gradoAuxiliar A) = (1,1) := (mem_filter.mp hi).2
  obtain ⟨ha,hg⟩ := Prod.mk.inj he
  have hq := Marca.fijaSitio A hv hc ha hg (libresLe A hv)
  obtain ⟨v,hv',hl,he'⟩ := cadenaUno A hq ha
  obtain ⟨_,ht,k,t,u,rfl,hu⟩ := Marca.retorno A hv hc hq hg hv' hl he'
  exact vueltaRed h i k t u hv' hu hl ht

theorem sinRedes {L' : Etiquetas X} (h : SinVuelta L') (j : ℕ) :
    redes X (grados (fichasRed L')) (sumasFinitas j T).1.choose 1 1 = 0 :=
  redesUno h _ (fun d hd => by
    obtain ⟨hv,hc,_,_⟩ := ((sumasFinitas j T).1.choose_spec.1 d).mp hd
    exact ⟨hv,hc⟩)

theorem conRedes {L' : Etiquetas X} (h : SinVuelta L') (j : ℕ) :
    conMarca X (grados (fichasRed L')) j 1 1 = 0 :=
  redesUno h _ (fun d hd => by
    obtain ⟨hv,hc,_,_⟩ := ((sumasFinitas j T).2.choose_spec.1 d).mp hd
    exact ⟨hv,hc⟩)

end

theorem lineal (Y : DatosRama n s J p b B K r D L R C w) (l : ℕ) :
    lee (serieU (Balance.motor Y) l) 1 1 =
      (s:ℂ) * (Balance.motor Y).ciclos 1 1 := by
  simp [serieU,leeDilata,ReinasUnica.tot,leeFin,leeDos,ordenes,
    sinMarca,sinRedes (sinVuelta Y)]

theorem marcada (Y : DatosRama n s J p b B K r D L R C w) (l : ℕ) :
    lee (serieV (Balance.motor Y) l) 1 1 = 0 := by
  simp [serieV,leeDilata,ReinasUnica.pos,leeFin,leeDos,ordenes,
    conRedes (sinVuelta Y)]

end
end ReinasEmpareja.Vacio
