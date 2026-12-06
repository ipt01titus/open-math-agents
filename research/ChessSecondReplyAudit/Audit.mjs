import { Chess } from './chess.mjs'
import { mkdirSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'

function requireCheck(ok, message) {
  if (!ok) throw new Error(message)
}

function coordinate(move) {
  return move.from + move.to + (move.promotion || '')
}

function checkTactics() {
  const board = new Chess()
  for (const move of ['e3', 'f6', 'Bd3']) requireCheck(board.move(move), move)
  const expected = {
    g5: 'Qh5#', h5: 'Bg6#', h6: 'Bg6#',
    a5: 'line', a6: 'line', b5: 'line', b6: 'line',
    c5: 'line', c6: 'line', Na6: 'line', Nc6: 'line'
  }
  const unresolved = []
  const replies = board.moves()
  requireCheck(replies.length === 19, 'Expected 19 legal black replies')
  for (const reply of replies) {
    board.move(reply)
    const mate = expected[reply]
    const variation = mate === 'line' ? ['Qh5+', 'g6', 'Bxg6+', 'hxg6', 'Qxg6#'] : mate ? [mate] : []
    if (!mate) unresolved.push(reply)
    for (let i = 0; i < variation.length; ++i) {
      if (i % 2 === 1) {
        const choices = board.moves()
        requireCheck(choices.length === 1 && choices[0] === variation[i], 'Non-forced reply after ' + reply)
      }
      const played = board.move(variation[i])
      requireCheck(played && played.san === variation[i], 'Invalid move after ' + reply)
    }
    if (mate) requireCheck(board.in_checkmate(), 'Missing mate after ' + reply)
    for (const _ of variation) board.undo()
    board.undo()
  }
  requireCheck(Object.keys(expected).length === 11 && unresolved.length === 8, 'Wrong partition')
  return unresolved.sort()
}

function enumerateOpenings() {
  const board = new Chess()
  const histories = []
  const positions = new Map()
  const pool = new Set(['g7g6', 'c7c6', 'b8c6'])
  let candidatePaths = 0
  function visit(moves) {
    const legal = board.moves({ verbose: true })
    if (moves.length < 3) {
      for (const move of legal) {
        board.move(move)
        visit([...moves, coordinate(move)])
        board.undo()
      }
      return
    }
    const replies = new Set(legal.map(coordinate))
    histories.push(replies)
    const exceptional = moves.join(' ') === 'e2e3 f7f6 f1d3'
    for (const move of legal) {
      const uci = coordinate(move)
      if (!pool.has(uci)) continue
      ++candidatePaths
      board.move(move)
      const fen = board.fen()
      const expected = exceptional && uci !== 'g7g6' ? 3 : 0
      requireCheck(!positions.has(fen) || positions.get(fen) === expected, 'Transposition conflict')
      positions.set(fen, expected)
      board.undo()
    }
  }
  visit([])

  // A covering pair must contain a move from the first row. Its partner must
  // be available in every row that lacks that move.
  const pairs = new Set()
  for (const first of histories[0]) {
    const missing = histories.filter(legal => !legal.has(first))
    requireCheck(missing.length, 'Unexpected singleton repertoire')
    for (const second of missing[0]) {
      if (missing.every(legal => legal.has(second))) pairs.add([first, second].sort().join(' '))
    }
  }
  const covering = [...pairs].sort()
  requireCheck(covering.join(',') === 'b8c6 g7g6,c7c6 g7g6', 'Unexpected covering repertoires')
  const fallback = histories.filter(replies => !replies.has('g7g6')).length
  requireCheck(histories.length === 8902 && fallback === 897, 'Wrong opening counts')
  requireCheck(candidatePaths === 23130 && positions.size === 14610, 'Wrong fourth-ply count')
  const fen = [...positions.keys()].sort()
  const distances = fen.map(key => positions.get(key))
  requireCheck(distances.filter(Boolean).length === 2, 'Wrong number of exceptional positions')
  return { histories: histories.length, candidatePaths, fallback, covering, fen, distances }
}

const eight = checkTactics()
const { fen, distances, ...summary } = enumerateOpenings()
if (process.argv.length > 3) throw new Error('Usage: node Audit.mjs [output-dir]')
if (process.argv[2]) {
  const dir = process.argv[2]
  mkdirSync(dir, { recursive: true })
  writeFileSync(join(dir, 'positions.fen'), fen.join('\n') + '\n')
  writeFileSync(join(dir, 'expected.txt'), distances.map((d, i) => i + ' ' + d).join('\n') + '\n')
}
console.log(JSON.stringify({ ...summary, distinctFEN: fen.length, remainingReplies: eight }, null, 2))
